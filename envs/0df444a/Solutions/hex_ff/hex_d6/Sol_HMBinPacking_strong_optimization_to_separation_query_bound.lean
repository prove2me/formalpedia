-- Prove2me | solution 1 for HMBinPacking.strong_optimization_to_separation_query_bound
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T15:22:06.995684+00:00
-- url     : https://prove2.me/submissions/88dddfc4-eb9e-4556-8923-58c718ba0482

import Mathlib
import Definitions.hex_d9.hex_3f.Def_HMBinPacking_Oracles
import Theorems.hex_fa.hex_4e.Thm_RationalPolytope_dyadic_ball_of_strict_separators
import Theorems.hex_8e.hex_2e.Thm_EdgeSublinearMWIS_Main_rounded_ellipsoid_estimates

/-! The ellipsoid ball determinant estimates are adapted from the accepted public
proof of EdgeSublinearMWIS.Main.rounded_ellipsoid_estimates, which credits
Edouard Bonnet, lax-109476, Apache-2.0. -/
open Matrix HMBinPacking ExponomialAssortment.FPTAS EdgeSublinearMWIS.Main.GLS
open EllipsoidRounding EllipsoidBounds EllipsoidCenter EllipsoidPrecision EllipsoidIteration EllipsoidSequence EllipsoidStateSize Cast
noncomputable section
namespace PackingAdaptivePolar

private theorem eigenvalue_le_of_form_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k : ℝ)
    (hbound : ∀ x, x ⬝ᵥ (A *ᵥ x) ≤ k * (x ⬝ᵥ x)) (i : ι) :
    hA.eigenvalues i ≤ k := by
  let v : ι → ℝ := (hA.eigenvectorBasis i).ofLp
  have hv : v ≠ 0 := by
    intro h
    apply hA.eigenvectorBasis.toBasis.ne_zero i
    ext j
    exact congrFun h j
  have hxx : 0 < v ⬝ᵥ v := by
    simpa using (dotProduct_star_self_pos_iff (v := v)).mpr hv
  have he : A *ᵥ v = hA.eigenvalues i • v := hA.mulVec_eigenvectorBasis i
  have h := hbound v
  rw [he, dotProduct_smul, smul_eq_mul] at h
  exact (mul_le_mul_iff_of_pos_right hxx).mp h

/-- A positive semidefinite shape bounded by `k I` has determinant at most `kⁿ`. -/
private theorem det_le_pow_of_form_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (k : ℝ)
    (hbound : ∀ x, x ⬝ᵥ (A *ᵥ x) ≤ k * (x ⬝ᵥ x)) :
    A.det ≤ k ^ Fintype.card ι := by
  rw [hA.1.det_eq_prod_eigenvalues]
  simpa [RCLike.ofReal_real_eq_id] using Finset.prod_le_prod
    (s := Finset.univ (α := ι)) (g := fun _ => k)
    (fun i _ => hA.eigenvalues_nonneg i)
    (fun i _ => eigenvalue_le_of_form_bound hA.1 k hbound i)


variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
private theorem quadratic_parallelogram (A : Matrix ι ι ℝ) (u v : ι → ℝ) :
    (u + v) ⬝ᵥ (A *ᵥ (u + v)) + (u - v) ⬝ᵥ (A *ᵥ (u - v)) =
      2 * (u ⬝ᵥ (A *ᵥ u)) + 2 * (v ⬝ᵥ (A *ᵥ v)) := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub]
  ring

/-- If a whole ball lies in an ellipsoid, its radius bounds the inverse shape
form. The ball and ellipsoid may have different centers. -/
private theorem inverse_form_bound_of_ball {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (z c : ι → ℝ) (r : ℝ) (hr : 0 < r)
    (hball : ∀ e : ι → ℝ, e ⬝ᵥ e ≤ r ^ 2 →
      (z + e - c) ⬝ᵥ (A⁻¹ *ᵥ (z + e - c)) ≤ 1) :
    ∀ u : ι → ℝ, u ⬝ᵥ (A⁻¹ *ᵥ u) ≤ (r ^ 2)⁻¹ * (u ⬝ᵥ u) := by
  intro u
  by_cases hu : u = 0
  · simp [hu]
  have hnorm : 0 < u ⬝ᵥ u := by
    simpa using (dotProduct_star_self_pos_iff (v := u)).mpr hu
  let t := r / Real.sqrt (u ⬝ᵥ u)
  let e := t • u
  have ht : 0 < t := div_pos hr (Real.sqrt_pos.mpr hnorm)
  have hsq : (Real.sqrt (u ⬝ᵥ u)) ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hnorm.le
  have he : e ⬝ᵥ e = r ^ 2 := by
    simp only [e, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    dsimp [t]
    field_simp
    nlinarith
  have hp := hball e he.le
  have hm := hball (-e) (by simpa using he.le)
  have hbase : 0 ≤ (z - c) ⬝ᵥ (A⁻¹ *ᵥ (z - c)) :=
    hA.inv.posSemidef.dotProduct_mulVec_nonneg _
  have hid := quadratic_parallelogram A⁻¹ (z - c) e
  have hp' : ((z - c) + e) ⬝ᵥ (A⁻¹ *ᵥ ((z - c) + e)) ≤ 1 := by
    have heq : (z - c) + e = z + e - c := by abel_nf
    rw [heq]
    exact hp
  have hm' : ((z - c) - e) ⬝ᵥ (A⁻¹ *ᵥ ((z - c) - e)) ≤ 1 := by
    have heq : (z - c) - e = z + -e - c := by abel_nf
    rw [heq]
    exact hm
  have hqe : e ⬝ᵥ (A⁻¹ *ᵥ e) ≤ 1 := by linarith
  have hqe' : t ^ 2 * (u ⬝ᵥ (A⁻¹ *ᵥ u)) ≤ 1 := by
    simpa only [e, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, ← mul_assoc, ← pow_two] using hqe
  have htform : t ^ 2 = r ^ 2 / (u ⬝ᵥ u) := by
    dsimp [t]
    rw [div_pow, hsq]
  rw [htform, div_mul_eq_mul_div] at hqe'
  have hscale : r ^ 2 * (u ⬝ᵥ (A⁻¹ *ᵥ u)) ≤ u ⬝ᵥ u :=
    (div_le_one hnorm).mp hqe'
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by simpa [mul_comm] using hscale)

/-- Containing a ball forces the determinant proxy used by the algorithm to
be at least the radius to the dimension. -/
private theorem sqrt_det_lower_bound_of_ball {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (z c : ι → ℝ) (r : ℝ) (hr : 0 < r)
    (hball : ∀ e : ι → ℝ, e ⬝ᵥ e ≤ r ^ 2 →
      (z + e - c) ⬝ᵥ (A⁻¹ *ᵥ (z + e - c)) ≤ 1) :
    r ^ Fintype.card ι ≤ Real.sqrt A.det := by
  have hbound := inverse_form_bound_of_ball hA z c r hr hball
  have hdet := det_le_pow_of_form_bound hA.inv.posSemidef ((r ^ 2)⁻¹) hbound
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, inv_pow] at hdet
  have ha := hA.det_pos
  have hrpow : 0 < (r ^ 2) ^ Fintype.card ι := pow_pos (sq_pos_of_pos hr) _
  have hd : (r ^ 2) ^ Fintype.card ι ≤ A.det := (inv_le_inv₀ ha hrpow).mp hdet
  have hs := Real.sq_sqrt ha.le
  have hsr := Real.sqrt_nonneg A.det
  have hrr : (r ^ Fintype.card ι) ^ 2 = (r ^ 2) ^ Fintype.card ι := by ring
  nlinarith [pow_nonneg hr.le (Fintype.card ι)]



private def dir {n : ℕ} (y : Fin n→ℚ) : (Fin n→ℚ) → Fin n→ℚ := (fun p : Fin n → ℚ =>
      match (List.finRange n).find? (fun i => decide (p i ≠ y i)) with
      | none => fun (j : Fin n) => if j.val = 0 then (1:ℚ) else 0
      | some i => fun j => (p j - y j) / |p i - y i|)

private theorem properties {n : ℕ} (hn : 2≤n) (y p : Fin n→ℚ) :
    1 ≤ realVector (dir y p) ⬝ᵥ realVector (dir y p) ∧
    (p≠y → ∃ t : ℝ, 0<t ∧ realVector (dir y p) = t • (qCast p - qCast y)) := by
  let find := (List.finRange n).find? (fun i=>decide (p i ≠ y i))
  have norm (i : Fin n) (h : |dir y p i|=1) : 1 ≤ realVector (dir y p) ⬝ᵥ realVector (dir y p) := by
    let u:=realVector (dir y p)
    have h' : |u i|=1 := by change |((dir y p i:ℚ):ℝ)|=1; exact_mod_cast h
    have hh:=Finset.single_le_sum (f:=fun j=>u j*u j) (fun j _=>mul_self_nonneg (u j)) (Finset.mem_univ i)
    have hsq : u i*u i=1 := by nlinarith [sq_abs (u i)]
    exact hsq ▸ hh
  cases h : find with
  | none =>
    have hf : (List.finRange n).find? (fun i=>decide (p i ≠ y i))=none := h
    have he : p=y := by
      funext i
      have hh := List.find?_eq_none.mp hf i (by simp)
      simpa using hh
    exact ⟨norm ⟨0,by omega⟩ (by simp only [dir,hf]; norm_num),fun hp=>False.elim (hp he)⟩
  | some i =>
    have hf : (List.finRange n).find? (fun i=>decide (p i ≠ y i))=some i := h
    have hi : p i ≠ y i := by simpa using List.find?_some hf
    have pos := abs_pos.mpr (sub_ne_zero.mpr hi)
    refine ⟨norm i (by simp only [dir,hf]; simp [abs_div,pos.ne']),?_⟩
    intro _
    refine ⟨(|((p i:ℝ)-(y i:ℝ))|)⁻¹,by exact_mod_cast (inv_pos.mpr pos),?_⟩
    ext j; simp only [realVector,dir,hf]; simp [qCast,div_eq_inv_mul]

private def state {n : ℕ} (f : (Fin n→ℚ)→Fin n→ℚ) :
    ℕ→Matrix (Fin n) (Fin n) ℚ × (Fin n→ℚ)
  | 0 => (1,0)
  | k+1 =>
    let s := state f k
    let g := gridDenominator (2*k+2) (2*n+4) n
    (roundedStepShape n s.1 (f s.2) g (stepAccuracy n),roundedCenter n s.1 (f s.2) s.2 g)

private theorem agree {n : ℕ} (f : (Fin n→ℚ)→Fin n→ℚ) (j : ℕ) :
    let a := fun k=>f (state f k).2
    shapes n a j = (state f j).1 ∧ centers n a 0 j = (state f j).2 := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    dsimp only at ih ⊢
    simp [shapes,centers,state,ih.1,ih.2]

private lemma dotCast {n : ℕ} (a b : Fin n→ℚ) :
    ((a ⬝ᵥ b : ℚ):ℝ) = qCast a ⬝ᵥ qCast b := by simp [dotProduct,qCast]
private lemma natlen (a : ℕ) : (encodeNat a).length=2*a.size+1 := by
  simp [encodeNat,Nat.size_eq_bits_len]; omega
private lemma ratlen (a : ℚ) : (encodeRat a).length=2*a.num.natAbs.size+2*a.den.size+3 := by
  simp [encodeRat,encodeInt,natlen]; omega

end PackingAdaptivePolar
open PackingAdaptivePolar

theorem solution {n : ℕ} (hn : 2 ≤ n) (V : Set (Fin n → ℚ)) (hV : V.Finite) (v : ℕ)
    (hv : ∀ x ∈ Set.extremePoints ℝ (convexHull ℝ (HMBinPacking.qCast '' V)),
      ∃ q : Fin n → ℚ, HMBinPacking.qCast q = x ∧ (HMBinPacking.encVec q).length ≤ v)
    (y : Fin n → ℚ) (opt : (Fin n → ℚ) → Fin n → ℚ)
    (hopt : ∀ u, HMBinPacking.qCast (opt u) ∈ convexHull ℝ (HMBinPacking.qCast '' V) ∧
      ∀ x ∈ convexHull ℝ (HMBinPacking.qCast '' V), HMBinPacking.qCast u ⬝ᵥ x ≤
        HMBinPacking.qCast u ⬝ᵥ HMBinPacking.qCast (opt u)) :
    let k := (n+1)*(n+1)+1+2*v*(n+1)
    let B := 6*(k+2*(HMBinPacking.encVec y).length+v+n+4)
    let N := thresholdSteps n B
    let cut := (fun p : Fin n → ℚ =>
      match (List.finRange n).find? (fun i => decide (p i ≠ y i)) with
      | none => fun (j : Fin n) => if j.val = 0 then (1:ℚ) else 0
      | some i => fun j => (p j - y j) / |p i - y i|)
    ∃ a : ℕ → Fin n → ℚ,
      (∀ j, a j = cut (opt (centers n a 0 j))) ∧
      (∀ j < N, (HMBinPacking.encVec (centers n a 0 j)).length ≤ n*(4*(stateHeight n N+1)+3)) ∧
      (HMBinPacking.qCast y ∈ convexHull ℝ (HMBinPacking.qCast '' V) ↔
        ∀ j < N, let u := centers n a 0 j; u ⬝ᵥ y ≤ u ⬝ᵥ opt u) ∧
      (∀ j < N, let u := centers n a 0 j
        u ⬝ᵥ opt u < u ⬝ᵥ y →
        HMBinPacking.IsSepAnswer (convexHull ℝ (HMBinPacking.qCast '' V)) y
          (false :: (HMBinPacking.encVec u ++ encodeRat (u ⬝ᵥ opt u)))) := by
  let k := (n+1)*(n+1)+1+2*v*(n+1)
  let B := 6*(k+2*(encVec y).length+v+n+4)
  let N := thresholdSteps n B
  let f := fun u=>dir y (opt u)
  let a := fun j=>f (state f j).2
  let u := centers n a 0
  let p := fun j=> opt (u j)
  have mu (j) : a j = dir y (p j) := congrArg f (agree f j).2.symm
  have hnrm (j) := (properties hn y (p j)).1
  have A := EdgeSublinearMWIS.Main.rounded_ellipsoid_estimates n hn a (fun j=>by rw [mu]; exact hnrm j)
  refine ⟨a,mu,?_,⟨?_,?_⟩,?_⟩
  · intro j hj
    change j < N at hj
    change (encVec (u j)).length ≤ n*(4*(stateHeight n N+1)+3)
    have hlen : (encVec (u j)).length=∑ i,(encodeRat (u j i)).length := by
      simp [encVec,List.sum_ofFn,Function.comp_def]
    rw [hlen]
    apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : Fin n=>4*(stateHeight n N+1)+3) ?_) (by simp)
    intro i _
    obtain ⟨num,den⟩ := A.centerHeight j i
    have hm : stateHeight n j ≤ stateHeight n N := by dsimp [stateHeight]; omega
    have bound (z : ℕ) (hz : z≤2^stateHeight n j) : z.size ≤ stateHeight n N+1 := by
      apply Nat.size_le.mpr
      exact hz.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    rw [ratlen]; have hn' := bound _ num; have hd' := bound _ den
    change (u j i).num.natAbs.size ≤ _ at hn'; change (u j i).den.size ≤ _ at hd'
    omega
  · intro hy j _
    have hh := (hopt (u j)).2 _ hy
    change u j ⬝ᵥ y ≤ u j ⬝ᵥ p j
    exact_mod_cast (show ((u j ⬝ᵥ y:ℚ):ℝ) ≤ ((u j ⬝ᵥ p j:ℚ):ℝ) by simpa only [dotCast] using hh)
  · intro h
    by_contra hy
    obtain ⟨z,ball⟩:=RationalPolytope.dyadic_ball_of_strict_separators V hV v hv y hy
    let r := ((2:ℝ)^B)⁻¹
    have hr : 0<r := by dsimp [r]; positivity
    have valid (e : Fin n→ℝ) (he : e ⬝ᵥ e ≤ r^2) := ball e he
    have inside (e : Fin n→ℝ) (he : e ⬝ᵥ e ≤ r^2) :
        (z+e-realVector (u N)) ⬝ᵥ ((realShape (shapes n a N))⁻¹ *ᵥ (z+e-realVector (u N))) ≤ 1 := by
      refine A.retained 0 (z+e) ?_ N ?_
      · have hz : realVector (0 : Fin n→ℚ) = 0 := by ext; simp [realVector]
        rw [hz,sub_zero]; exact (valid e he).1
      · intro j hj
        have hne : p j ≠ y := by
          intro hp; have hmem : qCast (p j) ∈ convexHull ℝ (qCast '' V) := (hopt (u j)).1
          rw [hp] at hmem; exact hy hmem
        obtain ⟨t,ht,htv⟩ := (properties hn y (p j)).2 hne
        rw [mu,htv,smul_dotProduct,smul_eq_mul]
        apply mul_nonpos_of_nonneg_of_nonpos ht.le
        have hh : qCast (u j) ⬝ᵥ qCast y ≤ qCast (u j) ⬝ᵥ qCast (p j) := by
          rw [← dotCast,← dotCast]
          exact_mod_cast (h j hj)
        have hg := (valid e he).2 (qCast (p j)) (hopt (u j)).1
        change 0 < (z+e) ⬝ᵥ (qCast y-qCast (p j)) at hg
        change (qCast (p j)-qCast y) ⬝ᵥ ((z+e)-qCast (u j)) ≤ 0
        rw [dotProduct_sub] at hg
        rw [dotProduct_sub,sub_dotProduct,sub_dotProduct,dotProduct_comm (qCast (p j)) (z+e),
          dotProduct_comm (qCast y) (z+e),dotProduct_comm (qCast (p j)) (qCast (u j)),
          dotProduct_comm (qCast y) (qCast (u j))]
        linarith
    have hd := sqrt_det_lower_bound_of_ball (A.conditioned N).1 z (realVector (u N)) r hr inside
    have hsmall := A.determinant B
    exact (not_lt_of_ge (by simpa [N,r] using hd)) hsmall
  · intro j _
    change u j ⬝ᵥ p j < u j ⬝ᵥ y → IsSepAnswer _ y (false::(encVec (u j)++encodeRat (u j ⬝ᵥ p j)))
    intro hj
    refine Or.inr ⟨u j,u j ⬝ᵥ p j,rfl,?_,?_⟩
    · intro x hx
      change qCast (u j) ⬝ᵥ x ≤ ((u j ⬝ᵥ p j:ℚ):ℝ)
      rw [dotCast]; exact (hopt (u j)).2 x hx
    · change ((u j ⬝ᵥ p j:ℚ):ℝ) < qCast (u j) ⬝ᵥ qCast y
      rw [←dotCast]; exact_mod_cast hj

end
