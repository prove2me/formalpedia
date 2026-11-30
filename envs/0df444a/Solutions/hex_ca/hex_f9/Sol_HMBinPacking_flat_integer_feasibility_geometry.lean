-- Prove2me | solution 1 for HMBinPacking.flat_integer_feasibility_geometry
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T13:19:59.330398+00:00
-- url     : https://prove2.me/submissions/0f6609de-bbf9-44e6-982d-ab1c4e4943a3

import Mathlib
import Definitions.hex_04.hex_93.Def_HMBinPacking_ILP
import Definitions.hex_85.hex_e4.Def_HMBinPacking_Encoding
import Theorems.hex_b7.hex_3a.Thm_HMBinPacking_lemma_1
import Theorems.hex_48.hex_db.Thm_HMBinPacking_lemma_4

open HMBinPacking
open ExponomialAssortment.FPTAS (encodeNat encodeInt encodeRat)

namespace PackingGeometry

private theorem prCompact (I : Instance) (r : Fin I.d → Fin I.d) : IsCompact (Pr I r) := by
  apply Set.Finite.isCompact_convexHull
  apply Set.Finite.image
  apply (Set.finite_Icc (0 : Fin I.d → ℤ) (fun _ => (I.B : ℤ))).subset
  intro x hx
  have hx' := hx.1
  change (∀ i, 0 ≤ x i) ∧ (∑ i, (I.s i : ℤ) * x i) ≤ (I.B : ℤ) at hx'
  refine ⟨hx'.1, fun i => ?_⟩
  have hs : (1 : ℤ) ≤ I.s i := by exact_mod_cast I.s_pos i
  have hterm : (I.s i : ℤ) * x i ≤ ∑ j, (I.s j : ℤ) * x j :=
    Finset.single_le_sum (f := fun j => (I.s j : ℤ) * x j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hx'.1 j)) (Finset.mem_univ i)
  have hle : x i ≤ (I.s i : ℤ) * x i := by simpa using (mul_le_mul_of_nonneg_right hs (hx'.1 i))
  exact hle.trans (hterm.trans hx'.2)

private theorem cappedClosed (I : Instance) (r : Fin I.d → Fin I.d) :
    IsClosed {v : (Fin I.d → ℝ) × ℝ | v ∈ Cr I r ∧ v.2 ≤ (I.b : ℝ)} := by
  let f : ℝ × (Fin I.d → ℝ) → (Fin I.d → ℝ) × ℝ := fun v => (v.1 • v.2, v.1)
  have hrepr : {v : (Fin I.d → ℝ) × ℝ | v ∈ Cr I r ∧ v.2 ≤ (I.b : ℝ)} =
      {(0, 0)} ∪ f '' (Set.Icc (0 : ℝ) (I.b : ℝ) ×ˢ Pr I r) := by
    ext v
    constructor
    · rintro ⟨hv, hb⟩
      rcases hv with h | ⟨p, hp, t, ht, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨(t,p), ⟨⟨ht.le,hb⟩,hp⟩,rfl⟩
    · rintro (h | ⟨⟨t,p⟩, ⟨ht,hp⟩, rfl⟩)
      · have hh : v = (0,0) := h
        subst v
        exact ⟨Or.inl rfl, Nat.cast_nonneg _⟩
      · change (t • p, t) ∈ Cr I r ∧ t ≤ (I.b : ℝ)
        refine ⟨?_, ht.2⟩
        rcases ht.1.eq_or_lt with h | h
        · change 0 = t at h
          subst t
          exact Or.inl (by simp)
        · exact Or.inr ⟨p,hp,t,h,rfl⟩
  rw [hrepr]
  exact isClosed_singleton.union (((isCompact_Icc.prod (prCompact I r)).image
    (show Continuous f from (continuous_fst.smul continuous_snd).prodMk continuous_fst)).isClosed)

private theorem coneSmul (I : Instance) (r : Fin I.d → Fin I.d)
    {v : (Fin I.d → ℝ) × ℝ} (hv : v ∈ Cr I r) {s : ℝ} (hs : 0 ≤ s) :
    s • v ∈ Cr I r := by
  rcases hv with h | ⟨p,hp,t,ht,rfl⟩
  · have h' : v = 0 := h
    rw [h', smul_zero]
    exact Or.inl rfl
  · rcases hs.eq_or_lt with h | h
    · subst s
      rw [zero_smul]
      exact Or.inl rfl
    · exact Or.inr ⟨p,hp,s*t,mul_pos h ht,Prod.ext (smul_smul _ _ _) rfl⟩

private theorem coneConvex (I : Instance) (r : Fin I.d → Fin I.d) : Convex ℝ (Cr I r) := by
  have hadd {v w : (Fin I.d → ℝ) × ℝ} (hv : v ∈ Cr I r) (hw : w ∈ Cr I r) :
      v + w ∈ Cr I r := by
    rcases hv with h | ⟨p,hp,s,hs,rfl⟩
    · have h' : v = 0 := h
      simpa [h'] using hw
    rcases hw with h | ⟨q,hq,t,ht,rfl⟩
    · have h' : w = 0 := h
      simpa [h'] using (show (s • p,s) ∈ Cr I r from Or.inr ⟨p,hp,s,hs,rfl⟩)
    have hst := add_pos hs ht
    refine Or.inr ⟨(s/(s+t)) • p + (t/(s+t)) • q,
      (convex_convexHull ℝ _) hp hq (div_nonneg hs.le hst.le) (div_nonneg ht.le hst.le)
        (by rw [← add_div, div_self hst.ne']), s+t, hst, Prod.ext ?_ rfl⟩
    change s • p + t • q = (s+t) • ((s/(s+t)) • p + (t/(s+t)) • q)
    rw [smul_add,smul_smul,smul_smul]
    congr 2 <;> field_simp
  intro x hx y hy a b ha hb hab
  exact hadd (coneSmul I r hx ha) (coneSmul I r hy hb)

private theorem closedAll {X J : Type*} [TopologicalSpace X] {P : J → X → Prop}
    (h : ∀ j, IsClosed {x | P j x}) : IsClosed {x | ∀ j, P j x} := by
  rw [show {x | ∀ j, P j x} = ⋂ j, {x | P j x} by ext x; simp]
  exact isClosed_iInter h

private theorem flatClosed (I : Instance) : IsClosed (KFlat I) := by
  let row := unflatten I
  have hr (r : Fin I.d → Fin I.d) : Continuous (fun y => row y r) :=
    (continuous_pi fun _ => continuous_apply _).prodMk (continuous_apply _)
  change IsClosed {y | (∑ r, (row y r).1 = fun i => (I.a i : ℝ)) ∧
    ∑ r, (row y r).2 = (I.b : ℝ) ∧
    (∀ r, 0 ≤ (row y r).2 ∧ (row y r).2 ≤ (I.b : ℝ)) ∧
    (∀ r i, 0 ≤ (row y r).1 i ∧ (row y r).1 i ≤ (I.a i : ℝ)) ∧
    ∀ r, row y r ∈ Cr I r}
  have hcap : IsClosed {y | ∀ r, row y r ∈ Cr I r ∧ (row y r).2 ≤ (I.b : ℝ)} :=
    closedAll (fun r => (cappedClosed I r).preimage (hr r))
  have hcoord : IsClosed {y | ∀ r i, 0 ≤ (row y r).1 i ∧ (row y r).1 i ≤ (I.a i : ℝ)} :=
    closedAll fun r => closedAll fun i => isClosed_Icc.preimage ((continuous_apply i).comp (hr r).fst)
  have hn : IsClosed {y | ∀ r, 0 ≤ (row y r).2 ∧ (row y r).2 ≤ (I.b : ℝ)} :=
    closedAll fun r => isClosed_Icc.preimage (hr r).snd
  have hz := isClosed_eq (continuous_finsetSum Finset.univ (fun r _ => (hr r).fst))
    (continuous_const (y := fun i => (I.a i : ℝ)))
  have hb := isClosed_eq (continuous_finsetSum Finset.univ (fun r _ => (hr r).snd))
    (continuous_const (y := (I.b : ℝ)))
  convert hz.inter (hb.inter (hn.inter (hcoord.inter hcap))) using 1
  ext y
  change (_ ∧ _ ∧ _ ∧ _ ∧ ∀ r, row y r ∈ Cr I r) ↔
    (_ ∧ _ ∧ _ ∧ _ ∧ ∀ r, row y r ∈ Cr I r ∧ (row y r).2 ≤ (I.b : ℝ))
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨a,b,c,d,fun r => ⟨e r,(c r).2⟩⟩
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨a,b,c,d,fun r => (e r).1⟩

private theorem flatConvex (I : Instance) : Convex ℝ (KFlat I) := by
  intro x hx y hy a b ha hb hab
  change unflatten I x ∈ KSet I at hx
  change unflatten I y ∈ KSet I at hy
  change unflatten I (a • x + b • y) ∈ KSet I
  have row (r) : unflatten I (a • x + b • y) r =
      a • unflatten I x r + b • unflatten I y r := rfl
  rcases hx with ⟨hxs,hxt,hxn,hxz,hxc⟩
  rcases hy with ⟨hys,hyt,hyn,hyz,hyc⟩
  refine ⟨?_, ?_, ?_, ?_, fun r => (row r) ▸ coneConvex I r (hxc r) (hyc r) ha hb hab⟩
  · change (∑ r, (a • (unflatten I x r).1 + b • (unflatten I y r).1)) = _
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hxs, hys,
      ← add_smul, hab, one_smul]
  · change (∑ r, (a • (unflatten I x r).2 + b • (unflatten I y r).2)) = _
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hxt, hyt,
      ← add_smul, hab, one_smul]
  · intro r
    exact (convex_Icc (0 : ℝ) (I.b : ℝ)) (hxn r) (hyn r) ha hb hab
  · intro r i
    exact (convex_Icc (0 : ℝ) (I.a i : ℝ)) (hxz r i) (hyz r i) ha hb hab

private theorem integerEquiv (I : Instance) :
    Feasible I ↔ ∃ z : Fin (D I) → ℤ, zCast z ∈ KFlat I := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := lemma_1 I h
    let z : Fin (D I) → ℤ := fun k =>
      let v := finProdFinEquiv.symm k
      let r := finFunctionFinEquiv.symm v.2
      Fin.lastCases (w r).2 (fun i => (w r).1 i) v.1
    refine ⟨z,?_⟩
    change unflatten I (zCast z) ∈ KSet I
    convert hw using 1
    funext r
    apply Prod.ext
    · funext i
      simp [unflatten, zCast, z, castPoint]
    · simp [unflatten, zCast, z, castPoint]
  · rintro ⟨z,hz⟩
    exact lemma_4 I ⟨fun r => (fun i => z (finProdFinEquiv (Fin.castSucc i, finFunctionFinEquiv r)),
      z (finProdFinEquiv (Fin.last I.d, finFunctionFinEquiv r))), hz⟩


private theorem codeNatLength (n : ℕ) : (encodeNat n).length = 2 * n.size + 1 := by
  simp [encodeNat, Nat.size_eq_bits_len, two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem partLength {w : List Bool} {ws : List (List Bool)} (hw : w ∈ ws) :
    w.length ≤ ws.flatten.length := by
  induction ws with
  | nil => simp at hw
  | cons v vs ih =>
    simp only [List.mem_cons] at hw
    simp only [List.flatten_cons, List.length_append]
    rcases hw with rfl | h
    · omega
    · have := ih h
      omega

private theorem lengthTwo (I : Instance) : 2 ≤ inputLength I := by
  simp only [inputLength, encodeInstance, List.length_append, codeNatLength]
  omega

private theorem box (I : Instance) (y : Fin (D I) → ℝ) (hy : y ∈ KFlat I) (k : Fin (D I)) :
    |y k| ≤ ((2 ^ inputLength I : ℚ) : ℝ) := by
  have hb : I.b < 2 ^ inputLength I := by
    apply Nat.size_le.mp
    simp only [inputLength, encodeInstance, List.length_append, codeNatLength]
    omega
  have ha (i : Fin I.d) : I.a i < 2 ^ inputLength I := by
    have hm : encodeNat (I.a i) ∈ List.ofFn (fun j => encodeNat (I.a j)) :=
      List.mem_ofFn.mpr ⟨i,rfl⟩
    have hd : (encodeNat (I.a i)).length ≤ (encodeNatVec I.a).length := partLength hm
    rw [codeNatLength] at hd
    apply Nat.size_le.mp
    simp only [inputLength, encodeInstance, List.length_append]
    omega
  change unflatten I y ∈ KSet I at hy
  obtain ⟨_, _, hn, hz, _⟩ := hy
  have bound {x : ℝ} {m : ℕ} (hx : 0 ≤ x ∧ x ≤ (m : ℝ)) (hm : m < 2 ^ inputLength I) :
      |x| ≤ ((2 ^ inputLength I : ℚ) : ℝ) := by
    rw [abs_of_nonneg hx.1]
    apply hx.2.trans
    exact_mod_cast hm.le
  obtain ⟨⟨j,l⟩,rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨r,rfl⟩ := finFunctionFinEquiv.surjective l
  refine Fin.lastCases ?_ (fun i => ?_) j
  · exact bound (hn r) hb
  · exact bound (hz r i) (ha i)

private theorem radiusLength (L : ℕ) : enc (2 ^ L : ℚ) = 2 * L + 7 := by
  rw [show (2 ^ L : ℚ) = ((2 ^ L : ℕ) : ℚ) by norm_cast]
  simp [enc,encodeRat,encodeInt,codeNatLength,Nat.size_pow,Nat.size_one]
  <;> omega

end PackingGeometry

theorem solution (I : Instance) :
    1 ≤ D I ∧ 1 ≤ (2 ^ inputLength I : ℚ) ∧ enc (2 ^ inputLength I : ℚ) = 2 * inputLength I + 7 ∧
    IsClosed (KFlat I) ∧ Convex ℝ (KFlat I) ∧
    (∀ y ∈ KFlat I, ∀ k, |y k| ≤ ((2 ^ inputLength I : ℚ) : ℝ)) ∧
    (Feasible I ↔ ∃ z : Fin (D I) → ℤ, zCast z ∈ KFlat I) := by
  refine ⟨?_, one_le_pow₀ (by norm_num), PackingGeometry.radiusLength _,
    PackingGeometry.flatClosed I, PackingGeometry.flatConvex I, PackingGeometry.box I,
    PackingGeometry.integerEquiv I⟩
  unfold D
  exact Nat.mul_pos (Nat.succ_pos _) (pow_pos I.d_pos _)

