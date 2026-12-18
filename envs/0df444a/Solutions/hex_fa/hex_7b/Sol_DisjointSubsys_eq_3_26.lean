-- Prove2me | solution 1 for DisjointSubsys.eq_3_26
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:57:10.28181+00:00
-- url     : https://prove2.me/submissions/c214e297-6a89-47a4-9be1-e7e77e06cbaf

import Mathlib
import Definitions.hex_c6.hex_b0.Def_DisjointSubsys_States
import Definitions.hex_43.hex_7c.Def_DisjointSubsys_Brickwork
import Definitions.hex_c9.hex_ff.Def_DisjointSubsys_Subsystem

noncomputable section

open DisjointSubsys
open Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder

namespace Eq31Aux

instance instSCMatrixGate (q : ℕ) :
    SecondCountableTopology (Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin q × Fin q → Fin q × Fin q → ℂ))

instance instSCGate (q : ℕ) : SecondCountableTopology (Gate q) :=
  TopologicalSpace.secondCountableTopology_induced _ _ Subtype.val

/-- `(Re tr S)² ≤ D · Re tr(S S)` for Hermitian `S` (Cauchy–Schwarz). -/
lemma re_trace_sq_le {ι : Type} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ)
    (hS : S.IsHermitian) :
    (S.trace.re) ^ 2 ≤ (Fintype.card ι : ℝ) * (S * S).trace.re := by
  have h1 : S.trace.re = ∑ i, (S i i).re := by
    simp [Matrix.trace, Complex.re_sum]
  have h2 : (S * S).trace.re = ∑ i, ∑ j, Complex.normSq (S j i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    have hij : S i j = star (S j i) := (hS.apply i j).symm
    rw [hij, Complex.normSq_apply]
    simp [Complex.mul_re]
  rw [h1, h2]
  calc (∑ i, (S i i).re) ^ 2 ≤ (Finset.univ.card : ℝ) * ∑ i, (S i i).re ^ 2 := by
        exact_mod_cast sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => (S i i).re)
    _ = (Fintype.card ι : ℝ) * ∑ i, (S i i).re ^ 2 := by rw [Finset.card_univ]
    _ ≤ (Fintype.card ι : ℝ) * ∑ i, ∑ j, Complex.normSq (S j i) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        refine Finset.sum_le_sum (fun i _ => ?_)
        calc (S i i).re ^ 2 ≤ Complex.normSq (S i i) := by
              rw [Complex.normSq_apply]; nlinarith [sq_nonneg (S i i).im]
          _ ≤ ∑ j, Complex.normSq (S j i) :=
              Finset.single_le_sum (f := fun j => Complex.normSq (S j i))
                (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)

/-- A unitary preserves unit vectors. -/
lemma isUnitVec_mulVec {q n : ℕ} (U : Matrix (Config q n) (Config q n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Config q n) ℂ) (φ : Config q n → ℂ) (hφ : IsUnitVec φ) :
    IsUnitVec (U *ᵥ φ) := by
  have hU' : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  unfold IsUnitVec at hφ ⊢
  have hc : ∀ w : Config q n → ℂ, ∑ x, ‖w x‖ ^ 2 = (∑ x, star (w x) * w x).re := by
    intro w
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re]
  rw [hc] at hφ ⊢
  rw [← hφ]
  congr 1
  have h1 : ∀ y y', ∑ x, star (U x y) * U x y' = if y = y' then 1 else 0 := by
    intro y y'
    have := congrFun (congrFun hU' y) y'
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.star_apply] using this
  calc ∑ x, star ((U *ᵥ φ) x) * (U *ᵥ φ) x
      = ∑ x, ∑ y, ∑ y', star (U x y * φ y) * (U x y' * φ y') := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp only [Matrix.mulVec, dotProduct]
        rw [star_sum, Finset.sum_mul_sum]
    _ = ∑ y, ∑ x, ∑ y', star (U x y * φ y) * (U x y' * φ y') := Finset.sum_comm
    _ = ∑ y, ∑ y', ∑ x, star (U x y * φ y) * (U x y' * φ y') := by
        refine Finset.sum_congr rfl (fun y _ => Finset.sum_comm)
    _ = ∑ y, ∑ y', star (φ y) * φ y' * ∑ x, star (U x y) * U x y' := by
        refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun y' _ => ?_))
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [star_mul']
        ring
    _ = ∑ y, star (φ y) * φ y := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        simp_rw [h1, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]
        simp

lemma merge_eq {q n : ℕ} (A : Finset (Fin n)) (x : A → Fin q)
    (z : {k : Fin n // k ∉ A} → Fin q) :
    merge A x z = (Equiv.piEquivPiSubtypeProd (fun k => k ∈ A) (fun _ => Fin q)).symm (x, z) :=
  rfl

lemma sum_config {q n : ℕ} (A : Finset (Fin n)) (F : Config q n → ℝ) :
    ∑ c, F c = ∑ x : A → Fin q, ∑ z : {k : Fin n // k ∉ A} → Fin q, F (merge A x z) := by
  rw [← (Equiv.piEquivPiSubtypeProd (fun k => k ∈ A) (fun _ => Fin q)).symm.sum_comp,
    Fintype.sum_prod_type]
  rfl

lemma reducedState_hermitian {q n : ℕ} (A : Finset (Fin n)) (ψ : Config q n → ℂ) :
    (reducedState A ψ).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, reducedState, star_sum, star_mul', Complex.star_def,
    Complex.conj_conj]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  ring

lemma reducedState_trace {q n : ℕ} (A : Finset (Fin n)) (ψ : Config q n → ℂ)
    (hψ : IsUnitVec ψ) : (reducedState A ψ).trace = 1 := by
  unfold IsUnitVec at hψ
  rw [sum_config A] at hψ
  simp only [Matrix.trace, Matrix.diag, reducedState]
  have : ∀ x z, ψ (merge A x z) * (starRingEnd ℂ) (ψ (merge A x z)) =
      ((‖ψ (merge A x z)‖ : ℂ) ^ 2) := by
    intro x z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  simp_rw [this]
  have h2 := congrArg (fun r : ℝ => (r : ℂ)) hψ
  push_cast at h2
  exact h2

/-- Part 1 for a single unitary: `4 D(ρ, I/D)² ≤ D tr ρ² - 1`. -/
lemma part1 {q n : ℕ} (hq : 0 < q) (A : Finset (Fin n)) (U : Matrix (Config q n) (Config q n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Config q n) ℂ) (φ : Config q n → ℂ) (hφ : IsUnitVec φ) :
    4 * traceDistance (rhoA A U φ) (maxMixed (A → Fin q)) ^ 2 ≤
      (Fintype.card (A → Fin q) : ℝ) * purity (rhoA A U φ) - 1 := by
  set ρ := rhoA A U φ with hρdef
  haveI : Nonempty (A → Fin q) := ⟨fun _ => ⟨0, hq⟩⟩
  set D : ℕ := Fintype.card (A → Fin q) with hDdef
  have hD : 0 < D := Fintype.card_pos
  have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hρh : ρ.IsHermitian := reducedState_hermitian A _
  have htr : ρ.trace = 1 := reducedState_trace A _ (isUnitVec_mulVec U hU φ hφ)
  set X : Matrix (A → Fin q) (A → Fin q) ℂ := ρ - maxMixed (A → Fin q) with hXdef
  have hmm : maxMixed (A → Fin q) = ((D : ℂ)⁻¹) • (1 : Matrix (A → Fin q) (A → Fin q) ℂ) := rfl
  have hXsa : IsSelfAdjoint X := by
    have hstar : star ((D : ℂ)⁻¹) = (D : ℂ)⁻¹ := by simp
    show Xᴴ = X
    rw [hXdef, conjTranspose_sub, hρh.eq, hmm, conjTranspose_smul, conjTranspose_one, hstar]
  have hXX : (X * X).trace.re = purity ρ - 1 / D := by
    rw [hXdef, hmm]
    have : (ρ - (D : ℂ)⁻¹ • (1 : Matrix (A → Fin q) (A → Fin q) ℂ)) *
        (ρ - (D : ℂ)⁻¹ • (1 : Matrix (A → Fin q) (A → Fin q) ℂ)) =
        ρ * ρ - (2 * (D : ℂ)⁻¹) • ρ + ((D : ℂ)⁻¹ * (D : ℂ)⁻¹) • 1 := by
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul]
      rw [two_mul, add_smul]
      abel
    rw [this, trace_add, trace_sub, trace_smul, trace_smul, trace_one, htr, ← hDdef]
    unfold purity
    simp only [Complex.add_re, Complex.sub_re, smul_eq_mul]
    have h1 : ((2 * (D : ℂ)⁻¹) * 1).re = 2 / D := by
      rw [show (2 * (D : ℂ)⁻¹) * 1 = ((2 / (D : ℝ) : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    have h2 : (((D : ℂ)⁻¹ * (D : ℂ)⁻¹) * (D : ℂ)).re = 1 / D := by
      rw [show ((D : ℂ)⁻¹ * (D : ℂ)⁻¹) * (D : ℂ) = ((1 / (D : ℝ) : ℝ) : ℂ) by
        push_cast; field_simp, Complex.ofReal_re]
    rw [h1, h2]
    ring
  have hTD : traceDistance ρ (maxMixed (A → Fin q)) = (CFC.abs X).trace.re / 2 := rfl
  have habsh : (CFC.abs X).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg X)).1
  have habs2 : CFC.abs X * CFC.abs X = X * X := by
    rw [CFC.abs_mul_abs]
    have : star X = X := hXsa
    rw [this]
  have hcs := re_trace_sq_le (CFC.abs X) habsh
  rw [habs2, hXX] at hcs
  rw [hTD]
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have : (D : ℝ) * (purity ρ - 1 / D) = D * purity ρ - 1 := by
    field_simp
  rw [this] at hcs
  nlinarith [hcs]


/-- The site map of a layer. -/
def siteMap (n : ℕ) (b : Bool) : Fin (n / 2) × Fin 2 → Fin n :=
  fun p => if p.2 = 0 then gateFst n b p.1 else gateSnd n b p.1

lemma gateSnd_false_val (n : ℕ) (hn : Even n) (j : Fin (n / 2)) :
    (gateSnd n false j).val = if 2 * j.val + 2 < n then 2 * j.val + 2 else 0 := by
  have hj := j.isLt
  have h2 : 2 * j.val + 2 ≤ n := by obtain ⟨m, hm⟩ := hn; omega
  simp only [gateSnd, Bool.false_eq_true, if_false]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : 2 * j.val + 2 = n := by omega
    rw [this, Nat.mod_self]

lemma siteMap_val (n : ℕ) (hn : Even n) (b : Bool) (j : Fin (n / 2)) (c : Fin 2) :
    (siteMap n b (j, c)).val = if b then 2 * j.val + c.val else
      (if c.val = 0 then 2 * j.val + 1 else (if 2 * j.val + 2 < n then 2 * j.val + 2 else 0)) := by
  fin_cases c <;> cases b <;> simp [siteMap, gateFst, gateSnd_false_val n hn] <;> simp [gateSnd]

lemma siteMap_injective (n : ℕ) (hn : Even n) (b : Bool) :
    Function.Injective (siteMap n b) := by
  rintro ⟨j, c⟩ ⟨j', c'⟩ h
  have hv := congrArg Fin.val h
  rw [siteMap_val n hn, siteMap_val n hn] at hv
  have hj := j.isLt
  have hj' := j'.isLt
  have hc := c.isLt
  have hc' := c'.isLt
  obtain ⟨m, hm⟩ := hn
  have key : j.val = j'.val ∧ c.val = c'.val := by
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hv <;>
      (try split_ifs at hv) <;> omega
  exact Prod.ext (Fin.ext key.1) (Fin.ext key.2)

lemma card_pairs (n : ℕ) (hn : Even n) : Fintype.card (Fin (n / 2) × Fin 2) = n := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact Nat.div_two_mul_two_of_even hn

/-- The coordinates of a configuration along the gate pairs of a layer. -/
lemma exists_pairEquiv {q : ℕ} (n : ℕ) (hn : Even n) (b : Bool) :
    ∃ Φ : Config q n ≃ (Fin (n / 2) → Fin q × Fin q),
      ∀ y j, Φ y j = (y (gateFst n b j), y (gateSnd n b j)) := by
  have hbij : Function.Bijective (siteMap n b) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨siteMap_injective n hn b, by rw [card_pairs n hn, Fintype.card_fin]⟩
  set e := Equiv.ofBijective _ hbij with he
  refine ⟨((Equiv.arrowCongr e.symm (Equiv.refl (Fin q))).trans
    (Equiv.curry _ _ _)).trans (Equiv.piCongrRight (fun _ => finTwoArrowEquiv (Fin q))), ?_⟩
  intro y j
  simp [Equiv.arrowCongr, Equiv.curry, finTwoArrowEquiv, he, siteMap]

lemma layer_unitary {q : ℕ} (n : ℕ) (hn : Even n) (b : Bool) (gates : Fin (n / 2) → Gate q) :
    layerMatrix b gates ∈ Matrix.unitaryGroup (Config q n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  obtain ⟨Φ, hΦ⟩ := exists_pairEquiv (q := q) n hn b
  set G : Fin (n / 2) → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ := fun j => (gates j : _)
    with hG
  have hL : ∀ x y, layerMatrix b gates x y = ∏ j, G j (Φ x j) (Φ y j) := by
    intro x y
    simp only [layerMatrix, hΦ, hG]
  have hGu : ∀ j a c, ∑ p, G j a p * star (G j c p) = if a = c then 1 else 0 := by
    intro j a c
    have h1 := Matrix.mem_unitaryGroup_iff.mp (gates j).2
    have := congrFun (congrFun h1 a) c
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.star_apply, hG] using this
  ext x z
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc ∑ y, layerMatrix b gates x y * star (layerMatrix b gates) y z
      = ∑ y, ∏ j, (G j (Φ x j) (Φ y j) * star (G j (Φ z j) (Φ y j))) := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Matrix.star_apply, hL, hL, star_prod, ← Finset.prod_mul_distrib]
    _ = ∑ Y : Fin (n / 2) → Fin q × Fin q, ∏ j, (G j (Φ x j) (Y j) * star (G j (Φ z j) (Y j))) :=
        Φ.sum_comp (fun Y => ∏ j, (G j (Φ x j) (Y j) * star (G j (Φ z j) (Y j))))
    _ = ∏ j, ∑ p, (G j (Φ x j) p * star (G j (Φ z j) p)) :=
        (Fintype.prod_sum (fun j p => G j (Φ x j) p * star (G j (Φ z j) p))).symm
    _ = ∏ j, (if Φ x j = Φ z j then (1 : ℂ) else 0) := by
        refine Finset.prod_congr rfl (fun j _ => hGu j _ _)
    _ = if x = z then 1 else 0 := by
        by_cases hxz : x = z
        · subst hxz; simp
        · rw [if_neg hxz]
          have : ∃ j, Φ x j ≠ Φ z j := by
            by_contra hc
            push Not at hc
            exact hxz (Φ.injective (funext hc))
          obtain ⟨j, hj⟩ := this
          exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

lemma foldl_unitary {q n t : ℕ} (hn : Even n) (g : Fin t → Fin (n / 2) → Gate q) (l : List (Fin t))
    (M : Matrix (Config q n) (Config q n) ℂ) (hM : M ∈ Matrix.unitaryGroup (Config q n) ℂ) :
    l.foldl (fun U s => layerMatrix (decide (s.val % 2 = 0)) (g s) * U) M ∈
      Matrix.unitaryGroup (Config q n) ℂ := by
  induction l generalizing M with
  | nil => exact hM
  | cons a l ih =>
    exact ih _ (Submonoid.mul_mem _ (layer_unitary n hn _ (g a)) hM)

lemma brickwork_unitary {q n t : ℕ} (hn : Even n) (g : Fin t → Fin (n / 2) → Gate q) :
    brickwork g ∈ Matrix.unitaryGroup (Config q n) ℂ :=
  foldl_unitary hn g _ 1 (Submonoid.one_mem _)

lemma cont_layer {q n t : ℕ} (b : Bool) (s : Fin t) :
    Continuous (fun g : Fin t → Fin (n / 2) → Gate q => layerMatrix b (g s)) := by
  apply continuous_pi; intro x
  apply continuous_pi; intro y
  simp only [layerMatrix]
  apply continuous_finsetProd
  intro j _
  have hcoe : Continuous (fun g : Fin t → Fin (n / 2) → Gate q =>
      ((g s j : Gate q) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) :=
    continuous_subtype_val.comp ((continuous_apply j).comp (continuous_apply s))
  exact (continuous_apply _).comp ((continuous_apply _).comp hcoe)

lemma cont_foldl {q n t : ℕ} (l : List (Fin t))
    (M : (Fin t → Fin (n / 2) → Gate q) → Matrix (Config q n) (Config q n) ℂ) (hM : Continuous M) :
    Continuous (fun g => l.foldl (fun U s => layerMatrix (decide (s.val % 2 = 0)) (g s) * U)
      (M g)) := by
  induction l generalizing M with
  | nil => exact hM
  | cons a l ih => exact ih _ ((cont_layer _ a).matrix_mul hM)

lemma cont_purity {q n t : ℕ} (A : Finset (Fin n)) (φ : Config q n → ℂ) :
    Continuous (fun g : Fin t → Fin (n / 2) → Gate q => purity (rhoA A (brickwork g) φ)) := by
  have hB : Continuous (fun g : Fin t → Fin (n / 2) → Gate q => brickwork g) :=
    cont_foldl _ (fun _ => 1) continuous_const
  have hv : Continuous (fun g : Fin t → Fin (n / 2) → Gate q => brickwork g *ᵥ φ) :=
    hB.matrix_mulVec continuous_const
  have hred : Continuous (fun ψ : Config q n → ℂ => reducedState A ψ) := by
    apply continuous_pi; intro x
    apply continuous_pi; intro y
    show Continuous (fun ψ : Config q n → ℂ =>
      ∑ z : ({k : Fin n // k ∉ A} → Fin q), ψ (merge A x z) * (starRingEnd ℂ) (ψ (merge A y z)))
    apply continuous_finsetSum
    intro z _
    exact (continuous_apply _).mul (Complex.continuous_conj.comp (continuous_apply _))
  have hρ : Continuous (fun g : Fin t → Fin (n / 2) → Gate q => rhoA A (brickwork g) φ) :=
    hred.comp hv
  unfold purity
  exact Complex.continuous_re.comp ((hρ.matrix_mul hρ).matrix_trace)

end Eq31Aux

namespace Eq325Aux

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The trace computed in the eigenbasis of a Hermitian matrix. -/
lemma trace_eq_sum_eigenbasis {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (M : Matrix ι ι ℂ) :
    M.trace = ∑ i, star (⇑(hA.eigenvectorBasis i)) ⬝ᵥ (M *ᵥ ⇑(hA.eigenvectorBasis i)) := by
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have h1 : M.trace = (star U * M * U).trace := by
    rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  rw [h1, Matrix.trace]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.star_apply, dotProduct, Matrix.mulVec,
    Pi.star_apply, hU, Matrix.IsHermitian.eigenvectorUnitary_apply]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

lemma star_dot_self_eigenbasis {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : ι) :
    star (⇑(hA.eigenvectorBasis i)) ⬝ᵥ ⇑(hA.eigenvectorBasis i) = 1 := by
  have h := hA.eigenvectorBasis.orthonormal.1 i
  have h2 : inner ℂ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i) = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, h]; norm_num
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h2
  exact h2

lemma td_ge {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    1 - (ρ.rank : ℝ) / (Fintype.card ι : ℝ) ≤ traceDistance ρ (maxMixed ι) := by
  classical
  set D : ℕ := Fintype.card ι with hDdef
  have hD : 0 < D := Fintype.card_pos
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  set X : Matrix ι ι ℂ := ρ - maxMixed ι with hXdef
  have hmm : maxMixed ι = ((D : ℂ)⁻¹) • (1 : Matrix ι ι ℂ) := rfl
  have hXsa : IsSelfAdjoint X := by
    have hstar : star ((D : ℂ)⁻¹) = (D : ℂ)⁻¹ := by simp
    show Xᴴ = X
    rw [hXdef, conjTranspose_sub, hρ.1.eq, hmm, conjTranspose_smul, conjTranspose_one, hstar]
  have htrX : X.trace = 0 := by
    rw [hXdef, trace_sub, htr, hmm, trace_smul, trace_one, smul_eq_mul, ← hDdef,
      inv_mul_cancel₀ hDC, sub_self]
  -- `D(ρ, I/D) = tr X⁻`
  have hpm : X⁺ = X + X⁻ := by
    have := CFC.posPart_sub_negPart X hXsa
    exact sub_eq_iff_eq_add.mp this
  have hTD : traceDistance ρ (maxMixed ι) = (X⁻).trace.re := by
    have habs : CFC.abs X = X⁺ + X⁻ := (CFC.posPart_add_negPart X hXsa).symm
    have h1 : traceNorm X = (CFC.abs X).trace.re := rfl
    unfold traceDistance
    rw [← hXdef, h1, habs, hpm, trace_add, trace_add, htrX, zero_add, Complex.add_re]
    ring
  rw [hTD]
  -- work in the eigenbasis of `ρ`
  set b := hρ.1.eigenvectorBasis with hbdef
  set lam := hρ.1.eigenvalues with hlamdef
  have hneg : (X⁻).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg X)
  have hposp : (X⁺).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg X)
  have hterm : ∀ i, (if lam i = 0 then (D : ℝ)⁻¹ else 0) ≤
      (star (⇑(b i)) ⬝ᵥ (X⁻ *ᵥ ⇑(b i))).re := by
    intro i
    have h0 : 0 ≤ (star (⇑(b i)) ⬝ᵥ (X⁻ *ᵥ ⇑(b i))).re :=
      (Complex.le_def.mp (hneg.dotProduct_mulVec_nonneg (⇑(b i)))).1
    have h1 : 0 ≤ (star (⇑(b i)) ⬝ᵥ (X⁺ *ᵥ ⇑(b i))).re :=
      (Complex.le_def.mp (hposp.dotProduct_mulVec_nonneg (⇑(b i)))).1
    have hXb : star (⇑(b i)) ⬝ᵥ (X *ᵥ ⇑(b i)) = (lam i : ℂ) - (D : ℂ)⁻¹ := by
      rw [hXdef, sub_mulVec, dotProduct_sub, hρ.1.mulVec_eigenvectorBasis, hmm, smul_mulVec,
        one_mulVec, dotProduct_smul, dotProduct_smul, star_dot_self_eigenbasis hρ.1 i]
      simp [lam]
    rw [hpm, add_mulVec, dotProduct_add, Complex.add_re, hXb] at h1
    have hre : ((lam i : ℂ) - (D : ℂ)⁻¹).re = lam i - (D : ℝ)⁻¹ := by
      simp
    rw [hre] at h1
    split_ifs with hl
    · rw [hl] at h1; linarith
    · exact h0
  have hsum : (X⁻).trace.re = ∑ i, (star (⇑(b i)) ⬝ᵥ (X⁻ *ᵥ ⇑(b i))).re := by
    rw [trace_eq_sum_eigenbasis hρ.1 (X⁻), Complex.re_sum]
  have hlow : ∑ i, (if lam i = 0 then (D : ℝ)⁻¹ else 0) ≤ (X⁻).trace.re := by
    rw [hsum]; exact Finset.sum_le_sum (fun i _ => hterm i)
  have hcount : ∑ i, (if lam i = 0 then (D : ℝ)⁻¹ else 0) =
      ((D : ℝ) - (ρ.rank : ℝ)) / D := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hrank : ρ.rank = Fintype.card {i // lam i ≠ 0} := hρ.1.rank_eq_card_non_zero_eigs
    have hc : (Finset.univ.filter fun i => lam i = 0).card + Fintype.card {i // lam i ≠ 0} = D := by
      rw [Fintype.card_subtype]
      exact Finset.card_filter_add_card_filter_not _
    have hcR : ((Finset.univ.filter fun i => lam i = 0).card : ℝ) = (D : ℝ) - (ρ.rank : ℝ) := by
      rw [hrank]
      have := congrArg (fun n : ℕ => (n : ℝ)) hc
      push_cast at this
      linarith
    rw [hcR]
    field_simp
  rw [hcount] at hlow
  have : 1 - (ρ.rank : ℝ) / D = ((D : ℝ) - ρ.rank) / D := by field_simp
  rw [this]
  exact hlow

end Eq325Aux


namespace E326Aux

variable {q n : ℕ}

lemma rank_add_le' {m k : Type} [Fintype m] [Fintype k] (A B : Matrix m k ℂ) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  calc Module.finrank ℂ (LinearMap.range (A.mulVecLin + B.mulVecLin))
      ≤ Module.finrank ℂ ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
        Submodule.finrank_mono (LinearMap.range_add_le _ _)
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _

lemma rank_sum_le_aux {ι : Type} [DecidableEq ι] {m k : Type} [Fintype m] [Fintype k]
    (M : ι → Matrix m k ℂ) (s : Finset ι) : (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact le_trans (rank_add_le' _ _) (Nat.add_le_add_left ih _)

lemma rank_sum_le' {ι : Type} [Fintype ι] {m k : Type} [Fintype m] [Fintype k]
    (M : ι → Matrix m k ℂ) : (∑ i, M i).rank ≤ ∑ i, (M i).rank := by
  classical
  exact rank_sum_le_aux M Finset.univ

/-- The coefficient matrix across `A | Aᶜ`. -/
def coef (A : Finset (Fin n)) (ψ : Config q n → ℂ) :
    Matrix (A → Fin q) ({k : Fin n // k ∉ A} → Fin q) ℂ :=
  fun x z => ψ (merge A x z)

lemma reducedState_eq_coef (A : Finset (Fin n)) (ψ : Config q n → ℂ) :
    reducedState A ψ = coef A ψ * (coef A ψ)ᴴ := by
  ext x y
  simp [reducedState, coef, Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma rank_reducedState (A : Finset (Fin n)) (ψ : Config q n → ℂ) :
    (reducedState A ψ).rank = (coef A ψ).rank := by
  rw [reducedState_eq_coef, Matrix.rank_self_mul_conjTranspose]

lemma sum_config_c (A : Finset (Fin n)) (F : Config q n → ℂ) :
    ∑ c, F c = ∑ x : A → Fin q, ∑ z : {k : Fin n // k ∉ A} → Fin q, F (merge A x z) := by
  rw [← (Equiv.piEquivPiSubtypeProd (fun k => k ∈ A) (fun _ => Fin q)).symm.sum_comp,
    Fintype.sum_prod_type]
  rfl

/-- If `X` decomposes across `A | Aᶜ` into `|S|` product terms, it multiplies the Schmidt rank by
at most `|S|`. -/
lemma rank_coef_mulVec_le (A : Finset (Fin n)) (X : Matrix (Config q n) (Config q n) ℂ)
    (ψ : Config q n → ℂ) {S : Type} [Fintype S]
    (P : S → Matrix (A → Fin q) (A → Fin q) ℂ)
    (Q : S → Matrix ({k : Fin n // k ∉ A} → Fin q) ({k : Fin n // k ∉ A} → Fin q) ℂ)
    (hX : ∀ x z x' z', X (merge A x z) (merge A x' z') = ∑ s, P s x x' * Q s z z') :
    (coef A (X *ᵥ ψ)).rank ≤ Fintype.card S * (coef A ψ).rank := by
  have hdec : coef A (X *ᵥ ψ) = ∑ s, P s * coef A ψ * (Q s)ᵀ := by
    ext x z
    simp only [coef, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    rw [sum_config_c A]
    simp_rw [hX]
    simp only [Finset.sum_mul]
    calc ∑ x', ∑ z', ∑ s, P s x x' * Q s z z' * ψ (merge A x' z')
        = ∑ x', ∑ s, ∑ z', P s x x' * Q s z z' * ψ (merge A x' z') := by
          refine Finset.sum_congr rfl (fun x' _ => Finset.sum_comm)
      _ = ∑ s, ∑ x', ∑ z', P s x x' * Q s z z' * ψ (merge A x' z') := Finset.sum_comm
      _ = ∑ s, ∑ z', ∑ x', P s x x' * ψ (merge A x' z') * Q s z z' := by
          refine Finset.sum_congr rfl (fun s _ => ?_)
          refine Finset.sum_comm.trans ?_
          refine Finset.sum_congr rfl (fun z' _ => Finset.sum_congr rfl (fun x' _ => by ring))
  rw [hdec]
  calc (∑ s, P s * coef A ψ * (Q s)ᵀ).rank ≤ ∑ s, (P s * coef A ψ * (Q s)ᵀ).rank :=
        rank_sum_le' _
    _ ≤ ∑ _s : S, (coef A ψ).rank := by
        refine Finset.sum_le_sum (fun s _ => ?_)
        exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
    _ = Fintype.card S * (coef A ψ).rank := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]

/-- A sum of `|S|` rank-one matrices has rank at most `|S|`. -/
lemma rank_coef_le_of_sum (A : Finset (Fin n)) (ψ : Config q n → ℂ) {S : Type} [Fintype S]
    (f : S → (A → Fin q) → ℂ) (g : S → ({k : Fin n // k ∉ A} → Fin q) → ℂ)
    (hψ : ∀ x z, ψ (merge A x z) = ∑ s, f s x * g s z) :
    (coef A ψ).rank ≤ Fintype.card S := by
  have hdec : coef A ψ = ∑ s, Matrix.vecMulVec (f s) (g s) := by
    ext x z
    simp only [coef, Matrix.sum_apply, Matrix.vecMulVec_apply]
    exact hψ x z
  rw [hdec]
  calc (∑ s, Matrix.vecMulVec (f s) (g s)).rank ≤ ∑ s, (Matrix.vecMulVec (f s) (g s)).rank :=
        rank_sum_le' _
    _ ≤ ∑ _s : S, (1 : ℕ) := Finset.sum_le_sum (fun s _ => Matrix.rank_vecMulVec_le _ _)
    _ = Fintype.card S := by simp


section Layer

variable (A : Finset (Fin n)) (b : Bool) (gates : Fin (n / 2) → Gate q)

/-- The gate pair `j` of the layer straddles the cut. -/
def cr (j : Fin (n / 2)) : Prop := ¬ ((gateFst n b j ∈ A) ↔ (gateSnd n b j ∈ A))

instance (j : Fin (n / 2)) : Decidable (cr A b j) := by unfold cr; infer_instance

/-- The `A`-site of a straddling pair. -/
def usite (j : Fin (n / 2)) : Fin n := if gateFst n b j ∈ A then gateFst n b j else gateSnd n b j

/-- The gate factor of the layer matrix. -/
def Fg (j : Fin (n / 2)) (c c' : Config q n) : ℂ :=
  (gates j : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (c (gateFst n b j), c (gateSnd n b j))
    (c' (gateFst n b j), c' (gateSnd n b j))

lemma layerMatrix_eq (c c' : Config q n) :
    layerMatrix b gates c c' = ∏ j, Fg (q := q) b gates j c c' := rfl

lemma usite_mem (j : Fin (n / 2)) (hj : cr A b j) : usite A b j ∈ A := by
  unfold usite
  unfold cr at hj
  split_ifs with h
  · exact h
  · by_contra h'
    exact hj ⟨fun h1 => absurd h1 h, fun h2 => absurd h2 h'⟩

/-- The other site of a straddling pair lies outside `A`. -/
lemma other_site (j : Fin (n / 2)) (hj : cr A b j) :
    (gateFst n b j = usite A b j ∧ gateSnd n b j ∉ A) ∨
      (gateSnd n b j = usite A b j ∧ gateFst n b j ∉ A) := by
  unfold usite
  unfold cr at hj
  by_cases h : gateFst n b j ∈ A
  · left
    rw [if_pos h]
    refine ⟨rfl, fun h' => hj ⟨fun _ => h', fun _ => h⟩⟩
  · right
    rw [if_neg h]
    exact ⟨rfl, h⟩

lemma Fg_congr (j : Fin (n / 2)) (c c' d d' : Config q n)
    (h1 : c (gateFst n b j) = d (gateFst n b j)) (h2 : c (gateSnd n b j) = d (gateSnd n b j))
    (h3 : c' (gateFst n b j) = d' (gateFst n b j)) (h4 : c' (gateSnd n b j) = d' (gateSnd n b j)) :
    Fg (q := q) b gates j c c' = Fg b gates j d d' := by
  simp only [Fg, h1, h2, h3, h4]

end Layer


section Layer2

variable (A : Finset (Fin n)) (b : Bool) (gates : Fin (n / 2) → Gate q)

/-- The `A`-part of the `α`-th term of the layer. -/
def Pf (α : {j // cr A b j} → Fin q × Fin q) (c c' : Config q n) : ℂ :=
  (∏ j, if cr A b j then 1 else if gateFst n b j ∈ A then Fg b gates j c c' else 1) *
    ∏ jj : {j // cr A b j},
      (if c (usite A b jj.1) = (α jj).1 ∧ c' (usite A b jj.1) = (α jj).2 then (1 : ℂ) else 0)

/-- The `Aᶜ`-part of the `α`-th term of the layer. -/
def Qf (α : {j // cr A b j} → Fin q × Fin q) (c c' : Config q n) : ℂ :=
  (∏ j, if cr A b j then 1 else if gateFst n b j ∈ A then 1 else Fg b gates j c c') *
    ∏ jj : {j // cr A b j}, Fg b gates jj.1 (Function.update c (usite A b jj.1) (α jj).1)
      (Function.update c' (usite A b jj.1) (α jj).2)

lemma layer_decomp (c c' : Config q n) :
    ∏ j, Fg (q := q) b gates j c c' =
      ∑ α : {j // cr A b j} → Fin q × Fin q, Pf A b gates α c c' * Qf A b gates α c c' := by
  have h3 : ∏ jj : {j // cr A b j}, Fg b gates jj.1 c c' =
      ∏ j, if cr A b j then Fg b gates j c c' else 1 := by
    rw [← Finset.prod_filter]
    exact (Finset.prod_subtype (Finset.univ.filter (cr A b))
      (fun j => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun j => Fg b gates j c c')).symm
  have hsplit : ∏ j, Fg b gates j c c' =
      (∏ j, if cr A b j then 1 else if gateFst n b j ∈ A then Fg b gates j c c' else 1) *
      (∏ j, if cr A b j then 1 else if gateFst n b j ∈ A then 1 else Fg b gates j c c') *
      ∏ jj : {j // cr A b j}, Fg b gates jj.1 c c' := by
    rw [h3, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    by_cases hc : cr A b j
    · simp [hc]
    · by_cases hA : gateFst n b j ∈ A <;> simp [hc, hA]
  have hexp : ∏ jj : {j // cr A b j}, Fg b gates jj.1 c c' =
      ∑ α : {j // cr A b j} → Fin q × Fin q, ∏ jj,
        ((if c (usite A b jj.1) = (α jj).1 ∧ c' (usite A b jj.1) = (α jj).2 then (1 : ℂ) else 0) *
          Fg b gates jj.1 (Function.update c (usite A b jj.1) (α jj).1)
            (Function.update c' (usite A b jj.1) (α jj).2)) := by
    rw [← Fintype.prod_sum (fun (jj : {j // cr A b j}) (p : Fin q × Fin q) =>
      (if c (usite A b jj.1) = p.1 ∧ c' (usite A b jj.1) = p.2 then (1 : ℂ) else 0) *
        Fg b gates jj.1 (Function.update c (usite A b jj.1) p.1)
          (Function.update c' (usite A b jj.1) p.2))]
    refine Finset.prod_congr rfl (fun jj _ => ?_)
    rw [Finset.sum_eq_single (c (usite A b jj.1), c' (usite A b jj.1))]
    · simp [Function.update_eq_self]
    · intro p _ hp
      rw [if_neg, zero_mul]
      intro h
      apply hp
      exact Prod.ext h.1.symm h.2.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsplit, hexp, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [Finset.prod_mul_distrib]
  simp only [Pf, Qf]
  ring

lemma merge_of_mem (x : A → Fin q) (z : {k : Fin n // k ∉ A} → Fin q) (k : Fin n) (h : k ∈ A) :
    merge A x z k = x ⟨k, h⟩ := by simp [merge, h]

lemma merge_of_not_mem (x : A → Fin q) (z : {k : Fin n // k ∉ A} → Fin q) (k : Fin n)
    (h : k ∉ A) : merge A x z k = z ⟨k, h⟩ := by simp [merge, h]

lemma Pf_local (α : {j // cr A b j} → Fin q × Fin q) (x x' : A → Fin q)
    (z z' w w' : {k : Fin n // k ∉ A} → Fin q) :
    Pf A b gates α (merge A x z) (merge A x' z') = Pf A b gates α (merge A x w) (merge A x' w') := by
  unfold Pf
  congr 1
  · refine Finset.prod_congr rfl (fun j _ => ?_)
    by_cases hc : cr A b j
    · simp [hc]
    · by_cases hA : gateFst n b j ∈ A
      · have hB : gateSnd n b j ∈ A := by
          unfold cr at hc; push Not at hc; exact hc.mp hA
        simp only [hc, hA, if_false, if_true]
        apply Fg_congr <;> simp [merge_of_mem A _ _ _ hA, merge_of_mem A _ _ _ hB]
      · simp [hc, hA]
  · refine Finset.prod_congr rfl (fun jj _ => ?_)
    have hu := usite_mem A b jj.1 jj.2
    rw [merge_of_mem A x z _ hu, merge_of_mem A x' z' _ hu, merge_of_mem A x w _ hu,
      merge_of_mem A x' w' _ hu]

lemma Qf_local (α : {j // cr A b j} → Fin q × Fin q) (x x' y y' : A → Fin q)
    (z z' : {k : Fin n // k ∉ A} → Fin q) :
    Qf A b gates α (merge A x z) (merge A x' z') = Qf A b gates α (merge A y z) (merge A y' z') := by
  unfold Qf
  congr 1
  · refine Finset.prod_congr rfl (fun j _ => ?_)
    by_cases hc : cr A b j
    · simp [hc]
    · by_cases hA : gateFst n b j ∈ A
      · simp [hc, hA]
      · have hB : gateSnd n b j ∉ A := by
          unfold cr at hc; push Not at hc; exact fun h => hA (hc.mpr h)
        simp only [hc, hA, if_false]
        apply Fg_congr <;> simp [merge_of_not_mem A _ _ _ hA, merge_of_not_mem A _ _ _ hB]
  · refine Finset.prod_congr rfl (fun jj _ => ?_)
    have hu := usite_mem A b jj.1 jj.2
    rcases other_site A b jj.1 jj.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hne : gateSnd n b jj.1 ≠ usite A b jj.1 := fun h => h2 (h ▸ hu)
      apply Fg_congr
      · rw [h1, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hne, Function.update_of_ne hne, merge_of_not_mem A _ _ _ h2,
          merge_of_not_mem A _ _ _ h2]
      · rw [h1, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hne, Function.update_of_ne hne, merge_of_not_mem A _ _ _ h2,
          merge_of_not_mem A _ _ _ h2]
    · have hne : gateFst n b jj.1 ≠ usite A b jj.1 := fun h => h2 (h ▸ hu)
      apply Fg_congr
      · rw [Function.update_of_ne hne, Function.update_of_ne hne, merge_of_not_mem A _ _ _ h2,
          merge_of_not_mem A _ _ _ h2]
      · rw [h1, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hne, Function.update_of_ne hne, merge_of_not_mem A _ _ _ h2,
          merge_of_not_mem A _ _ _ h2]
      · rw [h1, Function.update_self, Function.update_self]

/-- One brickwork layer multiplies the Schmidt rank by at most `q^{2c}`, `c` the number of
straddling gates. -/
lemma rank_layer (hq : 0 < q) (ψ : Config q n → ℂ) :
    (coef A (layerMatrix b gates *ᵥ ψ)).rank ≤
      q ^ (2 * (Finset.univ.filter (cr A b)).card) * (coef A ψ).rank := by
  set x₀ : A → Fin q := fun _ => ⟨0, hq⟩
  set z₀ : {k : Fin n // k ∉ A} → Fin q := fun _ => ⟨0, hq⟩
  have hcard : Fintype.card ({j // cr A b j} → Fin q × Fin q) =
      q ^ (2 * (Finset.univ.filter (cr A b)).card) := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype, pow_mul, sq]
  have h := rank_coef_mulVec_le A (layerMatrix b gates) ψ
    (S := {j // cr A b j} → Fin q × Fin q)
    (fun α x x' => Pf A b gates α (merge A x z₀) (merge A x' z₀))
    (fun α z z' => Qf A b gates α (merge A x₀ z) (merge A x₀ z')) (by
      intro x z x' z'
      rw [layerMatrix_eq, layer_decomp A b gates]
      refine Finset.sum_congr rfl (fun α _ => ?_)
      rw [Pf_local A b gates α x x' z z' z₀ z₀, Qf_local A b gates α x x' x₀ x₀ z z'])
  rwa [hcard] at h

end Layer2


section VecLayer

variable (A : Finset (Fin n)) (b : Bool) (w : Fin (n / 2) → Fin q × Fin q → ℂ)

/-- The pair factor of a pair-product vector. -/
def Fv (j : Fin (n / 2)) (c : Config q n) : ℂ := w j (c (gateFst n b j), c (gateSnd n b j))

def Pv (β : {j // cr A b j} → Fin q) (c : Config q n) : ℂ :=
  (∏ j, if cr A b j then 1 else if gateFst n b j ∈ A then Fv b w j c else 1) *
    ∏ jj : {j // cr A b j}, (if c (usite A b jj.1) = β jj then (1 : ℂ) else 0)

def Qv (β : {j // cr A b j} → Fin q) (c : Config q n) : ℂ :=
  (∏ j, if cr A b j then 1 else if gateFst n b j ∈ A then 1 else Fv b w j c) *
    ∏ jj : {j // cr A b j}, Fv b w jj.1 (Function.update c (usite A b jj.1) (β jj))

lemma vec_decomp (c : Config q n) :
    ∏ j, Fv (q := q) b w j c = ∑ β : {j // cr A b j} → Fin q, Pv A b w β c * Qv A b w β c := by
  have h3 : ∏ jj : {j // cr A b j}, Fv b w jj.1 c = ∏ j, if cr A b j then Fv b w j c else 1 := by
    rw [← Finset.prod_filter]
    exact (Finset.prod_subtype (Finset.univ.filter (cr A b))
      (fun j => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun j => Fv b w j c)).symm
  have hsplit : ∏ j, Fv b w j c =
      (∏ j, if cr A b j then 1 else if gateFst n b j ∈ A then Fv b w j c else 1) *
      (∏ j, if cr A b j then 1 else if gateFst n b j ∈ A then 1 else Fv b w j c) *
      ∏ jj : {j // cr A b j}, Fv b w jj.1 c := by
    rw [h3, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    by_cases hc : cr A b j
    · simp [hc]
    · by_cases hA : gateFst n b j ∈ A <;> simp [hc, hA]
  have hexp : ∏ jj : {j // cr A b j}, Fv b w jj.1 c =
      ∑ β : {j // cr A b j} → Fin q, ∏ jj,
        ((if c (usite A b jj.1) = β jj then (1 : ℂ) else 0) *
          Fv b w jj.1 (Function.update c (usite A b jj.1) (β jj))) := by
    rw [← Fintype.prod_sum (fun (jj : {j // cr A b j}) (s : Fin q) =>
      (if c (usite A b jj.1) = s then (1 : ℂ) else 0) *
        Fv b w jj.1 (Function.update c (usite A b jj.1) s))]
    refine Finset.prod_congr rfl (fun jj _ => ?_)
    rw [Finset.sum_eq_single (c (usite A b jj.1))]
    · simp [Function.update_eq_self]
    · intro s _ hs
      rw [if_neg (Ne.symm hs), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsplit, hexp, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  rw [Finset.prod_mul_distrib]
  simp only [Pv, Qv]
  ring

lemma Fv_congr (j : Fin (n / 2)) (c d : Config q n)
    (h1 : c (gateFst n b j) = d (gateFst n b j)) (h2 : c (gateSnd n b j) = d (gateSnd n b j)) :
    Fv (q := q) b w j c = Fv b w j d := by
  simp only [Fv, h1, h2]

lemma Pv_local (β : {j // cr A b j} → Fin q) (x : A → Fin q)
    (z z' : {k : Fin n // k ∉ A} → Fin q) :
    Pv A b w β (merge A x z) = Pv A b w β (merge A x z') := by
  unfold Pv
  congr 1
  · refine Finset.prod_congr rfl (fun j _ => ?_)
    by_cases hc : cr A b j
    · simp [hc]
    · by_cases hA : gateFst n b j ∈ A
      · have hB : gateSnd n b j ∈ A := by
          unfold cr at hc; push Not at hc; exact hc.mp hA
        simp only [hc, hA, if_false, if_true]
        apply Fv_congr <;> simp [merge_of_mem A _ _ _ hA, merge_of_mem A _ _ _ hB]
      · simp [hc, hA]
  · refine Finset.prod_congr rfl (fun jj _ => ?_)
    have hu := usite_mem A b jj.1 jj.2
    rw [merge_of_mem A x z _ hu, merge_of_mem A x z' _ hu]

lemma Qv_local (β : {j // cr A b j} → Fin q) (x y : A → Fin q)
    (z : {k : Fin n // k ∉ A} → Fin q) :
    Qv A b w β (merge A x z) = Qv A b w β (merge A y z) := by
  unfold Qv
  congr 1
  · refine Finset.prod_congr rfl (fun j _ => ?_)
    by_cases hc : cr A b j
    · simp [hc]
    · by_cases hA : gateFst n b j ∈ A
      · simp [hc, hA]
      · have hB : gateSnd n b j ∉ A := by
          unfold cr at hc; push Not at hc; exact fun h => hA (hc.mpr h)
        simp only [hc, hA, if_false]
        apply Fv_congr <;> simp [merge_of_not_mem A _ _ _ hA, merge_of_not_mem A _ _ _ hB]
  · refine Finset.prod_congr rfl (fun jj _ => ?_)
    have hu := usite_mem A b jj.1 jj.2
    rcases other_site A b jj.1 jj.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hne : gateSnd n b jj.1 ≠ usite A b jj.1 := fun h => h2 (h ▸ hu)
      apply Fv_congr
      · rw [h1, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hne, Function.update_of_ne hne, merge_of_not_mem A _ _ _ h2,
          merge_of_not_mem A _ _ _ h2]
    · have hne : gateFst n b jj.1 ≠ usite A b jj.1 := fun h => h2 (h ▸ hu)
      apply Fv_congr
      · rw [Function.update_of_ne hne, Function.update_of_ne hne, merge_of_not_mem A _ _ _ h2,
          merge_of_not_mem A _ _ _ h2]
      · rw [h1, Function.update_self, Function.update_self]

/-- A pair-product vector has Schmidt rank at most `q^c`, `c` the number of straddling pairs. -/
lemma rank_pairprod (hq : 0 < q) :
    (coef A (fun c => ∏ j, Fv (q := q) b w j c)).rank ≤ q ^ (Finset.univ.filter (cr A b)).card := by
  set x₀ : A → Fin q := fun _ => ⟨0, hq⟩
  set z₀ : {k : Fin n // k ∉ A} → Fin q := fun _ => ⟨0, hq⟩
  have hcard : Fintype.card ({j // cr A b j} → Fin q) = q ^ (Finset.univ.filter (cr A b)).card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype]
  have h := rank_coef_le_of_sum A (fun c => ∏ j, Fv (q := q) b w j c)
    (S := {j // cr A b j} → Fin q)
    (fun β x => Pv A b w β (merge A x z₀)) (fun β z => Qv A b w β (merge A x₀ z)) (by
      intro x z
      rw [vec_decomp A b w]
      refine Finset.sum_congr rfl (fun β _ => ?_)
      rw [Pv_local A b w β x z z₀, Qv_local A b w β x x₀ z])
  rwa [hcard] at h

end VecLayer


/-- The pair amplitude of a gate applied to a product of single-site vectors. -/
def wprod (b : Bool) (gates : Fin (n / 2) → Gate q) (v : Fin n → Fin q → ℂ) (j : Fin (n / 2))
    (s : Fin q × Fin q) : ℂ :=
  ∑ p : Fin q × Fin q, (gates j : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) s p *
    v (gateFst n b j) p.1 * v (gateSnd n b j) p.2

/-- A layer applied to a product vector gives a pair-product vector. -/
lemma layer_product (hn : Even n) (b : Bool) (gates : Fin (n / 2) → Gate q)
    (v : Fin n → Fin q → ℂ) :
    layerMatrix b gates *ᵥ (fun c => ∏ k, v k (c k)) =
      fun c => ∏ j, Fv b (wprod b gates v) j c := by
  funext c
  obtain ⟨Φ, hΦ⟩ := Eq31Aux.exists_pairEquiv (q := q) n hn b
  have hbij : Function.Bijective (Eq31Aux.siteMap n b) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨Eq31Aux.siteMap_injective n hn b, by rw [Eq31Aux.card_pairs n hn, Fintype.card_fin]⟩
  set e := Equiv.ofBijective _ hbij with he
  have hprod : ∀ c' : Config q n, ∏ k, v k (c' k) =
      ∏ j, (v (gateFst n b j) (c' (gateFst n b j)) * v (gateSnd n b j) (c' (gateSnd n b j))) := by
    intro c'
    rw [← e.prod_comp, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [Fin.prod_univ_two]
    simp [he, Eq31Aux.siteMap]
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [hprod, layerMatrix_eq]
  have hstep : ∀ c' : Config q n, (∏ j, Fg (q := q) b gates j c c') *
      ∏ j, (v (gateFst n b j) (c' (gateFst n b j)) * v (gateSnd n b j) (c' (gateSnd n b j))) =
      ∏ j, ((gates j : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (Φ c j) (Φ c' j) *
        v (gateFst n b j) (Φ c' j).1 * v (gateSnd n b j) (Φ c' j).2) := by
    intro c'
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    simp only [Fg, hΦ]
    ring
  simp_rw [hstep]
  rw [Φ.sum_comp (fun Y => ∏ j, ((gates j : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (Φ c j) (Y j) *
        v (gateFst n b j) (Y j).1 * v (gateSnd n b j) (Y j).2))]
  rw [← Fintype.prod_sum (fun j (p : Fin q × Fin q) =>
    (gates j : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (Φ c j) p *
        v (gateFst n b j) p.1 * v (gateSnd n b j) p.2)]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  simp only [Fv, wprod, hΦ]


/-- The number of straddling gates of a layer. -/
def crc (A : Finset (Fin n)) (b : Bool) : ℕ := (Finset.univ.filter (cr A b)).card

lemma rank_foldl (hq : 0 < q) (A : Finset (Fin n)) {t : ℕ} (g : Fin t → Fin (n / 2) → Gate q)
    (l : List (Fin t)) (M : Matrix (Config q n) (Config q n) ℂ) (ψ : Config q n → ℂ) :
    (coef A ((l.foldl (fun U s => layerMatrix (decide (s.val % 2 = 0)) (g s) * U) M) *ᵥ ψ)).rank ≤
      q ^ (2 * (l.map (fun s => crc A (decide (s.val % 2 = 0)))).sum) * (coef A (M *ᵥ ψ)).rank := by
  induction l generalizing M with
  | nil => simp
  | cons s l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    calc _ ≤ q ^ (2 * (l.map (fun s => crc A (decide (s.val % 2 = 0)))).sum) *
          (coef A ((layerMatrix (decide (s.val % 2 = 0)) (g s) * M) *ᵥ ψ)).rank := ih _
      _ ≤ q ^ (2 * (l.map (fun s => crc A (decide (s.val % 2 = 0)))).sum) *
          (q ^ (2 * crc A (decide (s.val % 2 = 0))) * (coef A (M *ᵥ ψ)).rank) := by
          gcongr
          rw [← Matrix.mulVec_mulVec]
          exact rank_layer A _ (g s) hq (M *ᵥ ψ)
      _ = _ := by rw [← mul_assoc, ← pow_add]; ring_nf


section Count

variable {m : ℕ} (ℓ : Fin (2 * m) → ℕ)

lemma iS_zero (hm : 0 < 2 * m) : intervalStart ℓ ⟨0, hm⟩ = 0 := by
  unfold intervalStart
  apply Finset.sum_eq_zero
  intro j _
  rw [if_neg]
  intro h
  rw [Fin.lt_def] at h
  exact Nat.not_lt_zero _ h

lemma iS_split (k : Fin (2 * m)) :
    intervalStart ℓ k + ℓ k = ∑ j : Fin (2 * m), ((if j < k then ℓ j else 0) + (if j = k then ℓ j else 0)) := by
  unfold intervalStart
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma iS_succ (k : Fin (2 * m)) (hk : k.val + 1 < 2 * m) :
    intervalStart ℓ ⟨k.val + 1, hk⟩ = intervalStart ℓ k + ℓ k := by
  rw [iS_split]
  unfold intervalStart
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h1 : j < k
  · have h2 : j < ⟨k.val + 1, hk⟩ := by rw [Fin.lt_def] at h1 ⊢; simp; omega
    have h3 : j ≠ k := ne_of_lt h1
    simp [h1, h2, h3]
  · by_cases h3 : j = k
    · subst h3
      have h2 : j < ⟨j.val + 1, hk⟩ := by rw [Fin.lt_def]; simp
      simp [h2]
    · have h4 : j.val ≠ k.val := fun h => h3 (Fin.ext h)
      have h2 : ¬ j < ⟨k.val + 1, hk⟩ := by
        rw [Fin.lt_def] at h1 ⊢; simp only [not_lt] at h1 ⊢; omega
      simp [h1, h2, h3]

lemma iS_last {n : ℕ} (hsum : ∑ k, ℓ k = n) (k : Fin (2 * m)) (hk : k.val + 1 = 2 * m) :
    intervalStart ℓ k + ℓ k = n := by
  rw [← hsum, iS_split]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h1 : j < k
  · simp [h1, ne_of_lt h1]
  · by_cases h3 : j = k
    · simp [h3]
    · exfalso
      have := j.isLt
      rw [Fin.lt_def] at h1
      have : j.val ≠ k.val := fun h => h3 (Fin.ext h)
      omega

lemma iS_mono (k k' : Fin (2 * m)) (h : k < k') :
    intervalStart ℓ k + ℓ k ≤ intervalStart ℓ k' := by
  rw [iS_split]
  unfold intervalStart
  refine Finset.sum_le_sum (fun j _ => ?_)
  by_cases h1 : j < k
  · simp [h1, ne_of_lt h1, lt_trans h1 h]
  · by_cases h3 : j = k
    · subst h3; simp [h]
    · simp [h1, h3]

lemma interval_unique (o : ℕ) (k k' : Fin (2 * m))
    (h1 : intervalStart ℓ k ≤ o ∧ o < intervalStart ℓ k + ℓ k)
    (h2 : intervalStart ℓ k' ≤ o ∧ o < intervalStart ℓ k' + ℓ k') : k = k' := by
  rcases lt_trichotomy k k' with h | h | h
  · have := iS_mono ℓ k k' h; omega
  · exact h
  · have := iS_mono ℓ k' k h; omega

lemma interval_exists {n : ℕ} (hm : 0 < 2 * m) (hsum : ∑ k, ℓ k = n) (o : ℕ) (ho : o < n) :
    ∃ k : Fin (2 * m), intervalStart ℓ k ≤ o ∧ o < intervalStart ℓ k + ℓ k := by
  set K := Finset.univ.filter (fun k : Fin (2 * m) => intervalStart ℓ k ≤ o) with hKdef
  have hK : K.Nonempty := ⟨⟨0, hm⟩, by simp [K, iS_zero ℓ hm]⟩
  have hk : K.max' hK ∈ K := Finset.max'_mem K hK
  refine ⟨K.max' hK, (Finset.mem_filter.mp hk).2, ?_⟩
  by_cases hlast : (K.max' hK).val + 1 < 2 * m
  · by_contra hc
    push Not at hc
    have hmem : (⟨(K.max' hK).val + 1, hlast⟩ : Fin (2 * m)) ∈ K := by
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [iS_succ ℓ _ hlast]
      exact hc
    have := Finset.le_max' K _ hmem
    rw [Fin.le_def] at this
    simp at this
  · have : (K.max' hK).val + 1 = 2 * m := by have := (K.max' hK).isLt; omega
    rw [iS_last ℓ hsum _ this]
    exact ho

end Count


section Boundary

variable {m : ℕ} (ℓ : Fin (2 * m) → ℕ) (r : Fin n)

/-- Offset of a site from the base point. -/
def off (p : Fin n) : ℕ := (p.val + n - r.val) % n

/-- The next site on the ring. -/
def succR (hn0 : 0 < n) (u : Fin n) : Fin n := ⟨(u.val + 1) % n, Nat.mod_lt _ hn0⟩

lemma off_lt (hn0 : 0 < n) (p : Fin n) : off r p < n := Nat.mod_lt _ hn0

lemma off_succR (hn0 : 0 < n) (u : Fin n) : off r (succR hn0 u) = (off r u + 1) % n := by
  unfold off succR
  simp only
  have hr := r.isLt
  rw [Nat.add_sub_assoc hr.le, Nat.add_sub_assoc hr.le, Nat.mod_add_mod, Nat.mod_add_mod]
  congr 1
  ring

lemma off_inj (p p' : Fin n) (h : off r p = off r p') : p = p' := by
  unfold off at h
  have hr := r.isLt
  rw [Nat.add_sub_assoc hr.le, Nat.add_sub_assoc hr.le] at h
  have h2 : p.val ≡ p'.val [MOD n] := Nat.ModEq.add_right_cancel' (n - r.val) h
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h2 p.isLt p'.isLt)

lemma succR_inj (hn0 : 0 < n) (u u' : Fin n) (h : succR hn0 u = succR hn0 u') : u = u' := by
  have h1 : (u.val + 1) % n = (u'.val + 1) % n := congrArg Fin.val h
  have h2 : u.val ≡ u'.val [MOD n] := Nat.ModEq.add_right_cancel' 1 h1
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h2 u.isLt u'.isLt)

lemma mem_alt_iff (p : Fin n) (k : Fin (2 * m))
    (hk : intervalStart ℓ k ≤ off r p ∧ off r p < intervalStart ℓ k + ℓ k) :
    p ∈ altSubsystem ℓ r ↔ k.val % 2 = 0 := by
  unfold altSubsystem
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k', hk', h1, h2⟩
    have := interval_unique ℓ _ k k' hk ⟨h1, h2⟩
    subst this
    exact hk'
  · intro h
    exact ⟨k, h, hk⟩

/-- The boundary edges `(u, u+1)` of the subsystem. -/
def Eset (hn0 : 0 < n) : Finset (Fin n) :=
  Finset.univ.filter (fun u : Fin n =>
    ¬ ((u ∈ altSubsystem ℓ r) ↔ (succR hn0 u ∈ altSubsystem ℓ r)))

lemma Eset_card_le (hn0 : 0 < n) (hm : 1 ≤ m) (hsum : ∑ k, ℓ k = n) :
    (Eset ℓ r hn0).card ≤ 2 * m := by
  have hm2 : 0 < 2 * m := by omega
  have hT : (Finset.univ.image (fun k : Fin (2 * m) => intervalStart ℓ k)).card ≤ 2 * m :=
    Finset.card_image_le.trans (by simp)
  refine le_trans (Finset.card_le_card_of_injOn (fun u => off r (succR hn0 u)) ?_ ?_) hT
  · intro u hu
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    by_contra hT'
    push Not at hT'
    have hu' := (Finset.mem_filter.mp hu).2
    apply hu'
    have ho := off_lt r hn0 u
    rw [off_succR] at hT'
    by_cases hlast : off r u + 1 = n
    · exfalso
      apply hT' ⟨0, hm2⟩
      rw [iS_zero ℓ hm2, hlast, Nat.mod_self]
    · have hlt : off r u + 1 < n := by omega
      rw [Nat.mod_eq_of_lt hlt] at hT'
      obtain ⟨k, hk1, hk2⟩ := interval_exists ℓ hm2 hsum (off r u) ho
      have hk3 : off r u + 1 < intervalStart ℓ k + ℓ k := by
        rcases Nat.lt_or_ge (off r u + 1) (intervalStart ℓ k + ℓ k) with h | h
        · exact h
        · exfalso
          have heq : off r u + 1 = intervalStart ℓ k + ℓ k := by omega
          by_cases hk : k.val + 1 < 2 * m
          · apply hT' ⟨k.val + 1, hk⟩
            rw [iS_succ ℓ k hk, heq]
          · have : k.val + 1 = 2 * m := by have := k.isLt; omega
            rw [iS_last ℓ hsum k this] at heq
            exact hlast heq
      have hs : off r (succR hn0 u) = off r u + 1 := by
        rw [off_succR, Nat.mod_eq_of_lt hlt]
      rw [mem_alt_iff ℓ r u k ⟨hk1, hk2⟩, mem_alt_iff ℓ r (succR hn0 u) k ⟨by omega, by omega⟩]
  · intro u _ u' _ h
    exact succR_inj hn0 u u' (off_inj r _ _ h)

end Boundary


section Parity

variable {m : ℕ} (ℓ : Fin (2 * m) → ℕ) (r : Fin n)

/-- Boundary edges of a given parity. -/
def Nb (hn0 : 0 < n) (b : Bool) : ℕ :=
  ((Eset ℓ r hn0).filter (fun u => decide (u.val % 2 = 0) = b)).card

lemma gateSnd_eq_succR (hn : Even n) (hn0 : 0 < n) (b : Bool) (j : Fin (n / 2)) :
    gateSnd n b j = succR hn0 (gateFst n b j) := by
  apply Fin.ext
  have hj := j.isLt
  obtain ⟨k, hk⟩ := hn
  cases b
  · simp [gateSnd, gateFst, succR]
  · simp only [gateSnd, gateFst, succR, if_true]
    rw [Nat.mod_eq_of_lt]
    omega

lemma crc_le (hn : Even n) (hn0 : 0 < n) (b : Bool) :
    crc (altSubsystem ℓ r) b ≤ Nb ℓ r hn0 b := by
  unfold crc Nb
  refine Finset.card_le_card_of_injOn (fun j => gateFst n b j) ?_ ?_
  · intro j hj
    have hcr : cr (altSubsystem ℓ r) b j := (Finset.mem_filter.mp hj).2
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Eset, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨?_, ?_⟩
    · rw [← gateSnd_eq_succR hn hn0]
      exact hcr
    · cases b
      · simp [gateFst]
      · simp [gateFst]
  · intro j _ j' _ h
    have h' := congrArg Fin.val h
    apply Fin.ext
    cases b <;> simp [gateFst] at h' <;> omega

lemma Nb_sum (hn0 : 0 < n) : Nb ℓ r hn0 true + Nb ℓ r hn0 false = (Eset ℓ r hn0).card := by
  unfold Nb
  rw [← Finset.card_filter_add_card_filter_not (s := Eset ℓ r hn0)
    (p := fun u => decide (u.val % 2 = 0) = true)]
  congr 2
  ext u
  simp

/-- Sum of the boundary counts over the first `t` layers. -/
def Esum (hn0 : 0 < n) (t : ℕ) : ℕ :=
  ∑ s ∈ Finset.range t, Nb ℓ r hn0 (decide (s % 2 = 0))

lemma Esum_add_two (hn0 : 0 < n) (t : ℕ) :
    Esum ℓ r hn0 (t + 2) = Esum ℓ r hn0 t + (Nb ℓ r hn0 true + Nb ℓ r hn0 false) := by
  unfold Esum
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · have h1 : (t + 1) % 2 = 1 := by omega
    simp [h, h1]
    ring
  · have h1 : (t + 1) % 2 = 0 := by omega
    simp [h, h1]
    ring

lemma Esum_le (hn0 : 0 < n) (t : ℕ) :
    2 * Esum ℓ r hn0 t ≤ t * (Nb ℓ r hn0 true + Nb ℓ r hn0 false) + Nb ℓ r hn0 true := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases t with _ | _ | t
    · simp [Esum]
    · simp [Esum]
      omega
    · rw [Esum_add_two]
      have := ih t (by omega)
      nlinarith

lemma Esum_even (hn0 : 0 < n) (t : ℕ) (ht : Even t) :
    2 * Esum ℓ r hn0 t ≤ t * (Nb ℓ r hn0 true + Nb ℓ r hn0 false) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases t with _ | _ | t
    · simp [Esum]
    · exfalso; exact (Nat.not_even_one) ht
    · rw [Esum_add_two]
      have ht' : Even t := by
        obtain ⟨k, hk⟩ := ht
        exact ⟨k - 1, by omega⟩
      have := ih t (by omega) ht'
      nlinarith

end Parity


lemma prod_merge (A : Finset (Fin n)) (v : Fin n → Fin q → ℂ) (x : A → Fin q)
    (z : {k : Fin n // k ∉ A} → Fin q) :
    ∏ k, v k (merge A x z k) = (∏ k : A, v k (x k)) * ∏ k : {k : Fin n // k ∉ A}, v k (z k) := by
  rw [← Finset.prod_mul_prod_compl A]
  congr 1
  · rw [← Finset.prod_coe_sort A]
    refine Finset.prod_congr rfl (fun k _ => ?_)
    rw [merge_of_mem A x z k k.2]
  · rw [Finset.prod_subtype (Aᶜ) (p := fun k => k ∉ A) (fun k => by simp)]
    refine Finset.prod_congr rfl (fun k _ => ?_)
    rw [merge_of_not_mem A x z k k.2]

end E326Aux

open E326Aux in
/-- **Eq. (3.26)** (Far from thermal before thermalization; arXiv:2609.00126v1, pp. 27–28),
corrected: the initial state is a product across `A|B`, and fully separable when the depth `t`
is odd. On a ring of `n` (even) qudits of local dimension `q ≥ 2`, let `A` consist of `m ≥ 1` disjoint intervals alternating with the `m`
intervals of its complement (lengths `ℓ k ≥ 1`, `Σ ℓ k = n`, any position `r`), `n_A = |A|`,
`D_A = q^{n_A}`. Let `φ` be a unit vector and `0 < δ < 1`. For every depth `t` with
`t ≤ ⌊n_A/(2m) − ln(1/(1−δ))/(2m ln q)⌋` such that `φ` is fully separable, or `t` is even and
`φ = u ⊗ w` is a product across `A|B` (the paper's "after t even layers"), and every choice of the two-qudit unitary gates of the
brickwork circuit `U_t`:
1. `rank ρ_A(U_t) ≤ q^{2tm}`;
2. `D(ρ_A(U_t), I_A/D_A) ≥ δ` (`ρ_A(U_t)` remains `δ`-far from the maximally mixed state). -/
theorem solution (q n m : ℕ) (hq : 2 ≤ q) (hn : Even n) (hm : 1 ≤ m)
    (ℓ : Fin (2 * m) → ℕ) (hℓ : ∀ k, 1 ≤ ℓ k) (hsum : ∑ k, ℓ k = n) (r : Fin n)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (φ : Config q n → ℂ) (hφ : IsUnitVec φ)
    (t : ℕ)
    (hprod : IsProductVec φ ∨
      (Even t ∧ ∃ (u : (altSubsystem ℓ r → Fin q) → ℂ)
          (w : ({k : Fin n // k ∉ altSubsystem ℓ r} → Fin q) → ℂ),
        ∀ x z, φ (merge (altSubsystem ℓ r) x z) = u x * w z))
    (ht : (t : ℝ) ≤ ((⌊((altSubsystem ℓ r).card : ℝ) / (2 * m) -
        1 / (2 * m * Real.log q) * Real.log (1 / (1 - δ))⌋ : ℤ) : ℝ))
    (g : Fin t → Fin (n / 2) → Gate q) :
    (rhoA (altSubsystem ℓ r) (brickwork g) φ).rank ≤ q ^ (2 * t * m) ∧
    δ ≤ traceDistance (rhoA (altSubsystem ℓ r) (brickwork g) φ)
      (maxMixed (altSubsystem ℓ r → Fin q)) := by
  have hq0 : 0 < q := by omega
  have hn0 : 0 < n := by
    have h1 := hℓ ⟨0, by omega⟩
    have h2 : ℓ ⟨0, by omega⟩ ≤ ∑ k, ℓ k :=
      Finset.single_le_sum (fun k _ => Nat.zero_le _) (Finset.mem_univ _)
    omega
  set A := altSubsystem ℓ r with hA
  have hN : Nb ℓ r hn0 true + Nb ℓ r hn0 false ≤ 2 * m := by
    rw [Nb_sum]; exact Eset_card_le ℓ r hn0 hm hsum
  have hcb : ∀ b, crc A b ≤ Nb ℓ r hn0 b := fun b => crc_le ℓ r hn hn0 b
  have hq1 : 1 ≤ q := by omega
  -- an `A|Aᶜ` product vector has Schmidt rank at most one
  have hrank1 : ∀ (ψ : Config q n → ℂ) (u : (A → Fin q) → ℂ)
      (w : ({k : Fin n // k ∉ A} → Fin q) → ℂ),
      (∀ x z, ψ (merge A x z) = u x * w z) → (coef A ψ).rank ≤ 1 := by
    intro ψ u w h
    have := rank_coef_le_of_sum A ψ (S := Unit) (fun _ x => u x) (fun _ z => w z)
      (by intro x z; simp [h x z])
    simpa using this
  have hrank : (rhoA A (brickwork g) φ).rank ≤ q ^ (2 * t * m) := by
    show (reducedState A (brickwork g *ᵥ φ)).rank ≤ _
    rw [rank_reducedState]
    have hlist_all : ((List.finRange t).map (fun s => crc A (decide (s.val % 2 = 0)))).sum ≤
        Esum ℓ r hn0 t := by
      rw [← Fin.sum_univ_def, Esum, Finset.sum_range]
      exact Finset.sum_le_sum (fun s _ => hcb _)
    rcases hprod with ⟨v, hv⟩ | ⟨hte, u, w, huw⟩
    · rcases Nat.eq_zero_or_pos t with h0 | hpos
      · subst h0
        have hb : brickwork g = 1 := by simp [brickwork]
        rw [hb, Matrix.one_mulVec]
        have := hrank1 φ (fun x => ∏ k : A, v k (x k)) (fun z => ∏ k : {k : Fin n // k ∉ A}, v k (z k))
          (by intro x z; rw [hv, prod_merge])
        simpa using this
      · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        have hb : brickwork g = ((List.finRange t').map Fin.succ).foldl
            (fun U s => layerMatrix (decide (s.val % 2 = 0)) (g s) * U)
            (layerMatrix (decide ((0 : Fin (t' + 1)).val % 2 = 0)) (g 0) * 1) := by
          unfold brickwork
          rw [List.finRange_succ, List.foldl_cons]
        rw [hb]
        have hφeq : φ = fun c => ∏ k, v k (c k) := funext hv
        have h0d : decide ((0 : Fin (t' + 1)).val % 2 = 0) = true := by simp
        have h2 := rank_pairprod A true (wprod true (g 0) v) hq0
        have hrest : (((List.finRange t').map Fin.succ).map
            (fun s => crc A (decide (s.val % 2 = 0)))).sum =
            ∑ j ∈ Finset.range t', crc A (decide ((j + 1) % 2 = 0)) := by
          rw [List.map_map, ← Fin.sum_univ_def, Finset.sum_range]
          rfl
        have hE : Esum ℓ r hn0 (t' + 1) =
            (∑ j ∈ Finset.range t', Nb ℓ r hn0 (decide ((j + 1) % 2 = 0))) + Nb ℓ r hn0 true := by
          unfold Esum
          rw [Finset.sum_range_succ']
          simp
        have hEle := Esum_le ℓ r hn0 (t' + 1)
        have hS : ∑ j ∈ Finset.range t', crc A (decide ((j + 1) % 2 = 0)) ≤
            ∑ j ∈ Finset.range t', Nb ℓ r hn0 (decide ((j + 1) % 2 = 0)) :=
          Finset.sum_le_sum (fun j _ => hcb _)
        have hT := hcb true
        have hexp : 2 * (∑ j ∈ Finset.range t', crc A (decide ((j + 1) % 2 = 0))) +
            crc A true ≤ 2 * (t' + 1) * m := by
          have h3 : (t' + 1) * (Nb ℓ r hn0 true + Nb ℓ r hn0 false) ≤ (t' + 1) * (2 * m) :=
            Nat.mul_le_mul_left _ hN
          rw [hE] at hEle
          nlinarith
        have h1 := rank_foldl hq0 A g ((List.finRange t').map Fin.succ)
          (layerMatrix (decide ((0 : Fin (t' + 1)).val % 2 = 0)) (g 0) * 1) φ
        rw [hrest] at h1
        refine le_trans h1 ?_
        have h4 : (coef A ((layerMatrix (decide ((0 : Fin (t' + 1)).val % 2 = 0)) (g 0) * 1) *ᵥ φ)).rank
            ≤ q ^ crc A true := by
          rw [Matrix.mul_one, h0d, hφeq, layer_product hn true (g 0) v]
          exact h2
        calc q ^ (2 * ∑ j ∈ Finset.range t', crc A (decide ((j + 1) % 2 = 0))) *
              (coef A ((layerMatrix (decide ((0 : Fin (t' + 1)).val % 2 = 0)) (g 0) * 1) *ᵥ φ)).rank
            ≤ q ^ (2 * ∑ j ∈ Finset.range t', crc A (decide ((j + 1) % 2 = 0))) *
              q ^ crc A true := Nat.mul_le_mul_left _ h4
          _ = q ^ (2 * (∑ j ∈ Finset.range t', crc A (decide ((j + 1) % 2 = 0))) +
              crc A true) := by rw [pow_add]
          _ ≤ q ^ (2 * (t' + 1) * m) := Nat.pow_le_pow_right hq0 hexp
    · have h1 := rank_foldl hq0 A g (List.finRange t) 1 φ
      rw [Matrix.one_mulVec] at h1
      have h2 := hrank1 φ u w huw
      have hEv := Esum_even ℓ r hn0 t hte
      have hexp : 2 * ((List.finRange t).map (fun s => crc A (decide (s.val % 2 = 0)))).sum ≤
          2 * t * m := by
        have h3 : t * (Nb ℓ r hn0 true + Nb ℓ r hn0 false) ≤ t * (2 * m) :=
          Nat.mul_le_mul_left _ hN
        nlinarith
      calc (coef A (brickwork g *ᵥ φ)).rank
          ≤ q ^ (2 * ((List.finRange t).map (fun s => crc A (decide (s.val % 2 = 0)))).sum) *
            (coef A φ).rank := h1
        _ ≤ q ^ (2 * ((List.finRange t).map (fun s => crc A (decide (s.val % 2 = 0)))).sum) * 1 := by
            gcongr
        _ ≤ q ^ (2 * t * m) := by rw [mul_one]; exact Nat.pow_le_pow_right hq0 hexp
  refine ⟨hrank, ?_⟩
  -- the trace distance
  have hψ : IsUnitVec (brickwork g *ᵥ φ) :=
    Eq31Aux.isUnitVec_mulVec _ (Eq31Aux.brickwork_unitary hn g) φ hφ
  have hpsd : (rhoA A (brickwork g) φ).PosSemidef := by
    show (reducedState A (brickwork g *ᵥ φ)).PosSemidef
    rw [reducedState_eq_coef]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  have htr : (rhoA A (brickwork g) φ).trace = 1 := Eq31Aux.reducedState_trace A _ hψ
  have hne : Nonempty (A → Fin q) := ⟨fun _ => ⟨0, hq0⟩⟩
  have htd := Eq325Aux.td_ge (rhoA A (brickwork g) φ) hpsd htr
  have hcardA : (Fintype.card (A → Fin q) : ℝ) = (q : ℝ) ^ A.card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]; push_cast; ring
  rw [hcardA] at htd
  -- `q^{2tm} ≤ (1 - δ) q^{|A|}`
  have hqR : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hlogq : 0 < Real.log q := Real.log_pos hqR
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hfl : (t : ℝ) ≤ (A.card : ℝ) / (2 * m) - 1 / (2 * m * Real.log q) * Real.log (1 / (1 - δ)) :=
    le_trans ht (Int.floor_le _)
  have hlog1 : Real.log (1 / (1 - δ)) = - Real.log (1 - δ) := by
    rw [one_div, Real.log_inv]
  rw [hlog1] at hfl
  have hkey : 2 * (t : ℝ) * m * Real.log q ≤ A.card * Real.log q + Real.log (1 - δ) := by
    have h2m : (0 : ℝ) < 2 * m := by positivity
    have e1 : (A.card : ℝ) / (2 * m) - 1 / (2 * m * Real.log q) * -Real.log (1 - δ) =
        (A.card * Real.log q + Real.log (1 - δ)) / (2 * m * Real.log q) := by
      field_simp
      ring
    rw [e1, le_div_iff₀ (by positivity)] at hfl
    linarith
  have hpow : ((q ^ (2 * t * m) : ℕ) : ℝ) ≤ (1 - δ) * (q : ℝ) ^ A.card := by
    have hpos1 : (0 : ℝ) < (q : ℝ) ^ (2 * t * m) := by positivity
    have hpos2 : (0 : ℝ) < (1 - δ) * (q : ℝ) ^ A.card := by
      have : (0 : ℝ) < 1 - δ := by linarith
      positivity
    push_cast
    rw [← Real.log_le_log_iff hpos1 hpos2, Real.log_pow, Real.log_mul (by linarith) (by positivity),
      Real.log_pow]
    push_cast
    linarith
  have hrankR : ((rhoA A (brickwork g) φ).rank : ℝ) ≤ (1 - δ) * (q : ℝ) ^ A.card :=
    le_trans (by exact_mod_cast hrank) hpow
  have hqA : (0 : ℝ) < (q : ℝ) ^ A.card := by positivity
  have : ((rhoA A (brickwork g) φ).rank : ℝ) / (q : ℝ) ^ A.card ≤ 1 - δ := by
    rw [div_le_iff₀ hqA]; linarith
  linarith
