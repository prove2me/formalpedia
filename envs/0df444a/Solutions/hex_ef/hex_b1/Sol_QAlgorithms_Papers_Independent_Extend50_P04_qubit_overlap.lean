-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P04.qubit_overlap
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T16:06:14.695592+00:00
-- url     : https://prove2.me/submissions/0053abc9-4625-4e73-ba68-e901d338f16d

import Definitions.hex_1d.hex_6b.Def_QAlgorithms_Papers_Independent_Extend50_P04

noncomputable section

open QAlgorithms.Papers.Independent.Extend50.P04
open scoped Matrix MatrixOrder ComplexConjugate ComplexOrder

attribute [local instance] Classical.propDecidable

namespace QubitOverlap

/-! The Bell embedding and the matrix functional calculus. -/

private theorem transposedSwap_eq (d N : ℕ) (a : Fin N) :
    transposedSwap d N a = (d : ℂ) • pbtBellProjector d N a := by
  ext x y
  have hd : d ≠ 0 := by
    intro h
    exact (Nat.not_lt_zero x.2.val) (h ▸ x.2.isLt)
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have h : (x.1, y.2) = (Function.update y.1 a x.2, y.1 a) ↔
      x.1 a = x.2 ∧ y.1 a = y.2 ∧ ∀ i, i ≠ a → x.1 i = y.1 i := by
    constructor
    · intro he
      have hp := congrArg Prod.fst he
      have hq := congrArg Prod.snd he
      exact ⟨by simpa using congrFun hp a, hq.symm,
        fun i hi => by simpa [Function.update_of_ne hi] using congrFun hp i⟩
    · rintro ⟨hx, hy, hs⟩
      refine Prod.ext (funext fun i => ?_) hy.symm
      by_cases hi : i = a
      · subst i
        simpa using hx
      · simpa [Function.update_of_ne hi] using hs i hi
  change (if (x.1, y.2) = (Function.update y.1 a x.2, y.1 a) then 1 else 0) =
    (d : ℂ) * (if x.1 a = x.2 ∧ y.1 a = y.2 ∧ ∀ i, i ≠ a → x.1 i = y.1 i
      then (d : ℂ)⁻¹ else 0)
  simp [h, mul_ite, hd']

private abbrev Spectators (d n : ℕ) := Fin n → Fin d

private def bellEmbedding (d n : ℕ) (a : Fin (n + 1)) :
    Matrix (Alice d (n + 1)) (Spectators d n) ℂ :=
  fun x y => if x.1 a = x.2 ∧ deletePort a x.1 = y then 1 else 0

private theorem deletePort_eq_iff {d n : ℕ} (a : Fin (n + 1))
    (x y : Fin (n + 1) → Fin d) :
    deletePort a x = deletePort a y ↔ ∀ i, i ≠ a → x i = y i := by
  constructor
  · intro h i hi
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    exact congrFun h j
  · intro h
    funext j
    exact h (a.succAbove j) (a.succAbove_ne j)

private theorem bellEmbedding_mul_adjoint (d n : ℕ) (a : Fin (n + 1)) :
    bellEmbedding d n a * (bellEmbedding d n a)ᴴ = transposedSwap d (n + 1) a := by
  rw [transposedSwap_eq]
  ext x y
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (deletePort a x.1)]
  · simp only [bellEmbedding, Matrix.conjTranspose_apply, and_true, Matrix.smul_apply,
      pbtBellProjector, smul_eq_mul, ← deletePort_eq_iff]
    have hd : (d : ℂ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.zero_lt_of_lt x.2.isLt)
    by_cases hx : x.1 a = x.2 <;> by_cases hy : y.1 a = y.2 <;>
      by_cases hxy : deletePort a x.1 = deletePort a y.1 <;>
      simp [hx, hy, hxy, eq_comm, hd]
  · intro j _ hj
    simp [bellEmbedding, Ne.symm hj]
  · simp

set_option maxHeartbeats 1000000 in
private theorem adjoint_mul_bellEmbedding (d n : ℕ) (a : Fin (n + 1)) :
    (bellEmbedding d n a)ᴴ * bellEmbedding d n a = (d : ℂ) • 1 := by
  ext u v
  rw [Matrix.mul_apply]
  let e := Equiv.prodCongr (Fin.insertNthEquiv (fun _ : Fin (n + 1) => Fin d) a)
    (Equiv.refl (Fin d))
  have hentry (b : Fin d) (w : Spectators d n) (c : Fin d) (t : Spectators d n) :
      bellEmbedding d n a (e ((b, w), c)) t =
        if b = c ∧ w = t then 1 else 0 := by
    let z : Fin (n + 1) → Fin d := a.insertNth (α := fun _ => Fin d) b w
    change (if z a = c ∧ deletePort a z = t then 1 else 0) = _
    have hz : deletePort a (a.insertNth (α := fun _ => Fin d) b w) = w := by
      funext k
      exact Fin.insertNth_apply_succAbove _ _ _ _
    simp [z, hz]
  rw [← e.sum_comp]
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Fintype.sum_prod_type, hentry]
  by_cases huv : u = v
  · subst v
    have hf (b : Fin d) (w : Spectators d n) :
        (∑ c : Fin d, star (if b = c ∧ w = u then (1 : ℂ) else 0) *
          (if b = c ∧ w = u then 1 else 0)) = if w = u then 1 else 0 := by
      rw [Finset.sum_eq_single b]
      · by_cases h : w = u <;> simp [h]
      · intro c _ hc
        simp [Ne.symm hc]
      · simp
    simp_rw [hf]
    simp
  · have hf (b c : Fin d) (w : Spectators d n) :
        star (if b = c ∧ w = u then (1 : ℂ) else 0) *
          (if b = c ∧ w = v then 1 else 0) = 0 := by
      by_cases heq : w = u
      · subst w
        simp [huv]
      · simp [heq]
    simp_rw [hf]
    simp [huv]

private theorem positiveRoot_eq_of_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hB : B.PosSemidef) (h : B * B = A) : positiveRoot A = B := by
  have hA : 0 ≤ A := by
    rw [← h]
    simpa [pow_two] using (hB.pow 2).nonneg
  rw [positiveRoot, ← cfcₙ_eq_cfc (f := Real.sqrt) (hf0 := Real.sqrt_zero), ← CFC.sqrt_eq_real_sqrt A hA]
  exact (CFC.sqrt_eq_iff A B hA hB.nonneg).2 h

private theorem positiveRoot_rectangular {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℂ) {D : Matrix κ κ ℂ}
    (hD : D.PosSemidef) (hGram : D * (Xᴴ * X) * D = 1) :
    positiveRoot (X * Xᴴ) = X * D * Xᴴ := by
  apply positiveRoot_eq_of_square (hD.mul_mul_conjTranspose_same X)
  calc
    (X * D * Xᴴ) * (X * D * Xᴴ) = X * (D * (Xᴴ * X) * D) * Xᴴ := by
      simp only [Matrix.mul_assoc]
    _ = X * Xᴴ := by rw [hGram, Matrix.mul_one]

private theorem cfc_mulVec_eigen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) (t : ℝ) (v : ι → ℂ)
    (hv : A *ᵥ v = (t : ℂ) • v) : cfc f A *ᵥ v = (f t : ℂ) • v := by
  let U := hA.eigenvectorUnitary
  have hu : (U : Matrix ι ι ℂ) * (star U : Matrix ι ι ℂ) = 1 := Unitary.coe_mul_star_self U
  have hu' : (star U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 := Unitary.coe_star_mul_self U
  let y := (star U : Matrix ι ι ℂ) *ᵥ v
  have hv' : (U : Matrix ι ι ℂ) *ᵥ y = v := by
    rw [show y = (star U : Matrix ι ι ℂ) *ᵥ v from rfl,
      Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]
  have he := congrArg (fun w => (star U : Matrix ι ι ℂ) *ᵥ w) hv
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_smul] at he
  change ((star U : Matrix ι ι ℂ) * A) *ᵥ v = (t : ℂ) • y at he
  have hdiag : Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *ᵥ y = (t : ℂ) • y := by
    rw [show A = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
        (star U : Matrix ι ι ℂ) from hA.spectral_theorem, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hu', Matrix.one_mul,
      ← Matrix.mulVec_mulVec] at he
    exact he
  have hfdiag : Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *ᵥ y = (f t : ℂ) • y := by
    funext i
    have hi := congrFun hdiag i
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi ⊢
    by_cases hy : y i = 0
    · simp [hy]
    · have heq : hA.eigenvalues i = t := by
        exact_mod_cast mul_right_cancel₀ hy hi
      rw [heq]
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  change ((U : Matrix ι ι ℂ) * Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
      (star U : Matrix ι ι ℂ)) *ᵥ v = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change (U : Matrix ι ι ℂ) *ᵥ (Matrix.diagonal _ *ᵥ y) = _
  rw [hfdiag, Matrix.mulVec_smul, hv']

private def BellRel {d N : ℕ} (a : Fin N) (x y : Alice d N) : Prop :=
    x.1 a = x.2 ∧ y.1 a = y.2 ∧ ∀ k, k ≠ a → x.1 k = y.1 k

private theorem transposedSwap_apply {d N : ℕ} (a : Fin N) (x y : Alice d N) :
    transposedSwap d N a x y = if BellRel a x y then 1 else 0 := by
  have hd : (d : ℂ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.zero_lt_of_lt x.2.isLt)
  rw [transposedSwap_eq, Matrix.smul_apply, smul_eq_mul]
  have he : pbtBellProjector d N a x y = if BellRel a x y then (d : ℂ)⁻¹ else 0 := by
    unfold pbtBellProjector BellRel
    split <;> rfl
  rw [he]
  by_cases h : BellRel a x y
  · rw [if_pos h, if_pos h, mul_inv_cancel₀ hd]
  · rw [if_neg h, if_neg h, mul_zero]

private def swapPorts {d N : ℕ} (i j : Fin N) (x : Alice d N) : Alice d N :=
  (x.1 ∘ Equiv.swap i j, x.2)

private theorem bellRel_comp {d N : ℕ} {i j : Fin N} (hij : i ≠ j) (x y w : Alice d N) :
    BellRel i x w ∧ BellRel j w y ↔
      BellRel j (swapPorts i j x) y ∧ w = (Function.update x.1 i (x.1 j), x.1 j) := by
  constructor
  · rintro ⟨⟨hxi, hwi, hxw⟩, ⟨hwj, hyj, hwy⟩⟩
    have hxj : x.1 j = w.2 := (hxw _ hij.symm).trans hwj
    refine ⟨⟨by simpa [swapPorts] using hxi, hyj, ?_⟩, Prod.ext (funext fun k => ?_) hxj.symm⟩
    · intro k hkj
      by_cases hki : k = i
      · subst k
        simpa [swapPorts] using hxj.trans (hwi.symm.trans (hwy _ hij))
      · simpa [swapPorts, Equiv.swap_apply_of_ne_of_ne hki hkj] using
          (hxw _ hki).trans (hwy _ hkj)
    · by_cases hki : k = i
      · subst k
        simpa using hwi.trans hxj.symm
      · simpa [Function.update_of_ne hki] using (hxw _ hki).symm
  · rintro ⟨⟨hxi, hyj, hxy⟩, rfl⟩
    refine ⟨⟨by simpa [swapPorts] using hxi, by simp, ?_⟩, ?_, hyj, ?_⟩
    · intro k hk
      simp [Function.update_of_ne hk]
    · simp [Function.update_of_ne hij.symm]
    · intro k hkj
      by_cases hki : k = i
      · subst k
        simpa [swapPorts] using hxy i hij
      · simpa [swapPorts, Function.update_of_ne hki, Equiv.swap_apply_of_ne_of_ne hki hkj] using
          hxy k hkj

private theorem transposedSwap_mul_of_ne {d N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (x y : Alice d N) :
    (transposedSwap d N i * transposedSwap d N j) x y =
      transposedSwap d N j (swapPorts i j x) y := by
  rw [Matrix.mul_apply, transposedSwap_apply]
  simp_rw [transposedSwap_apply]
  have hterm (w : Alice d N) :
      (if BellRel i x w then (1 : ℂ) else 0) * (if BellRel j w y then 1 else 0) =
        if BellRel j (swapPorts i j x) y ∧ w = (Function.update x.1 i (x.1 j), x.1 j)
        then 1 else 0 := by
    by_cases hi : BellRel i x w <;> by_cases hj : BellRel j w y
    · rw [if_pos hi, if_pos hj, if_pos ((bellRel_comp hij x y w).mp ⟨hi, hj⟩), one_mul]
    · rw [if_pos hi, if_neg hj, if_neg (fun h => hj ((bellRel_comp hij x y w).mpr h).2), mul_zero]
    · rw [if_neg hi, if_pos hj, if_neg (fun h => hi ((bellRel_comp hij x y w).mpr h).1), zero_mul]
    · rw [if_neg hi, if_neg hj, if_neg (fun h => hi ((bellRel_comp hij x y w).mpr h).1), zero_mul]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (Function.update x.1 i (x.1 j), x.1 j)]
  · simp
  · intro w _ hw
    simp [hw]
  · simp

private theorem matching_spectral_weight (a b : ℝ) (hb : 0 < b) (hab : b < a) :
    ((a - b + 1) / (a - b) / a + (a - b - 1) / (a - b) / b) =
      (a + b - 1) / (a * b) := by
  have ha : 0 < a := hb.trans hab
  field_simp [ha.ne', hb.ne', sub_ne_zero.mpr hab.ne']
  ring

private theorem binomial_weight (N l : ℕ) (hN : 0 < N) (hl : 2 * l < N) :
    (((N : ℝ) - 2 * l + 1) / Real.sqrt ((N : ℝ) + 1 - l) +
      ((N : ℝ) - 2 * l - 1) / Real.sqrt (l + 1)) ^ 2 * (N.choose l : ℝ) =
      qubitBracket N l ^ 2 := by
  have hlN : l ≤ N := by omega
  have ha : (0 : ℝ) < (N : ℝ) + 1 - l := by
    have : (l : ℝ) ≤ (N : ℝ) := by exact_mod_cast hlN
    linarith
  have hN' : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hchooseA : ((N + 1).choose l : ℝ) / ((N : ℝ) + 1) =
      (N.choose l : ℝ) / ((N : ℝ) + 1 - l) := by
    have h := Nat.choose_mul_succ_eq N l
    have haux : ((N + 1).choose l : ℝ) * ((N : ℝ) + 1 - l) =
        (N.choose l : ℝ) * ((N : ℝ) + 1) := by
      have hle : l ≤ N + 1 := by omega
      exact_mod_cast (by simpa [Nat.mul_comm] using h.symm :
        (N + 1).choose l * (N + 1 - l) = N.choose l * (N + 1))
    exact (div_eq_div_iff hN'.ne' ha.ne').2 haux
  have hchooseB : ((N + 1).choose (l + 1) : ℝ) / ((N : ℝ) + 1) =
      (N.choose l : ℝ) / (l + 1) := by
    apply (div_eq_div_iff hN'.ne' (by positivity)).2
    have h := Nat.choose_mul_succ_eq N l
    have h' := Nat.choose_succ_right_eq (N + 1) l
    exact_mod_cast h'.trans h.symm
  unfold qubitBracket
  rw [hchooseA, hchooseB, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)]
  conv_lhs => rw [← Real.sq_sqrt (show 0 ≤ (N.choose l : ℝ) by positivity)]
  ring

private theorem compress_cfc_of_quadratic {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (L : Matrix κ ι ℂ)
    (v : ι → ℂ) (a b : ℝ) (hab : a ≠ b) (m : ℂ)
    (hquad : A *ᵥ (A *ᵥ v) = ((a : ℂ) + (b : ℂ)) • (A *ᵥ v) - (a * b : ℂ) • v)
    (hmean : L *ᵥ (A *ᵥ v) = m • (L *ᵥ v)) (f : ℝ → ℝ) :
    L *ᵥ (cfc f A *ᵥ v) =
      ((f a : ℂ) * ((m - b) / (a - b)) + (f b : ℂ) * (((a : ℂ) - m) / (a - b))) • (L *ᵥ v) := by
  let c : ℂ := (a : ℂ) - b
  have hc : c ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
  let u := c⁻¹ • (A *ᵥ v - (b : ℂ) • v)
  have hcu : c • u = A *ᵥ v - (b : ℂ) • v := by
    simp [u, smul_smul, hc]
  have hau : A *ᵥ u = (a : ℂ) • u := by
    dsimp [u]
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, hquad]
    module
  have hbv : A *ᵥ (v - u) = (b : ℂ) • (v - u) := by
    rw [Matrix.mulVec_sub, hau]
    have hv' : A *ᵥ v = c • u + (b : ℂ) • v := (sub_eq_iff_eq_add.mp hcu.symm)
    rw [hv']
    dsimp [c]
    module
  have hf : cfc f A *ᵥ v = (f a : ℂ) • u + (f b : ℂ) • (v - u) := by
    conv_lhs => rw [show v = u + (v - u) by abel, Matrix.mulVec_add]
    rw [cfc_mulVec_eigen hA f a u hau, cfc_mulVec_eigen hA f b (v - u) hbv]
  rw [hf]
  have hLu : L *ᵥ u = ((m - b) / c) • (L *ᵥ v) := by
    simp only [u, Matrix.mulVec_smul, Matrix.mulVec_sub, hmean, ← sub_smul, smul_smul]
    congr 1
    ring
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, hLu]
  change _ = ((f a : ℂ) * ((m - b) / c) + (f b : ℂ) * (((a : ℂ) - m) / c)) • _
  have hcoef : (1 : ℂ) - (m - b) / c = ((a : ℂ) - m) / c := by
    field_simp
    dsimp [c]
    ring
  rw [← hcoef]
  module

/-! Identities for exchanging two qubit ports. -/

private theorem swapPorts_comm {d N : ℕ} (i j : Fin N) (x : Alice d N) :
    swapPorts i j x = swapPorts j i x := by
  simp only [swapPorts, Equiv.swap_comm i j]

private theorem swapPorts_cancel {d N : ℕ} (i j : Fin N) (x : Alice d N) :
    swapPorts i j (swapPorts i j x) = x := by
  apply Prod.ext
  · funext k
    exact congrArg x.1 (Equiv.swap_apply_self i j k)
  · rfl

private theorem permuted_row_pair {N : ℕ} (a i j : Fin N)
    (hai : a ≠ i) (haj : a ≠ j) (hij : i ≠ j) (x : Alice 2 N) (F : Alice 2 N → ℂ) :
    F (swapPorts a j (swapPorts i j x)) + F (swapPorts a i (swapPorts i j x)) =
      F (swapPorts a i x) + F (swapPorts a j x) + F (swapPorts i j x) - F x := by
  have hrep : x.1 a = x.1 i ∨ x.1 a = x.1 j ∨ x.1 i = x.1 j := by
    have ha := (x.1 a).isLt
    have hi := (x.1 i).isLt
    have hj := (x.1 j).isLt
    simp only [Fin.ext_iff]
    omega
  rcases hrep with h | h | h
  · have h1 : swapPorts a i x = x := by
      apply Prod.ext
      · funext k
        by_cases hka : k = a
        · subst k; simpa [swapPorts] using h.symm
        by_cases hki : k = i
        · subst k; simpa [swapPorts] using h
        simp [swapPorts, Equiv.swap_apply_of_ne_of_ne hka hki]
      · rfl
    have h2 : swapPorts a j (swapPorts i j x) = swapPorts i j x := by
      apply Prod.ext
      · funext k
        by_cases hka : k = a
        · subst k
          simpa [swapPorts, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hai haj] using h.symm
        by_cases hkj : k = j
        · subst k
          simpa [swapPorts, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hai haj] using h
        simp [swapPorts, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hka hkj]
      · rfl
    have h3 : swapPorts a i (swapPorts i j x) = swapPorts a j x := by
      apply Prod.ext
      · funext k
        by_cases hka : k = a
        · subst k; simp [swapPorts, Function.comp_apply]
        by_cases hki : k = i
        · subst k
          simpa [swapPorts, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hai haj,
            Equiv.swap_apply_of_ne_of_ne hai.symm hij] using h
        by_cases hkj : k = j
        · subst k
          simpa [swapPorts, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne haj.symm hij.symm]
            using h.symm
        simp [swapPorts, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hka hki,
          Equiv.swap_apply_of_ne_of_ne hki hkj, Equiv.swap_apply_of_ne_of_ne hka hkj]
      · rfl
    rw [h1, h2, h3]
    abel
  · have h1 : swapPorts a j x = x := by
      apply Prod.ext
      · funext k
        by_cases hka : k = a
        · subst k; simpa [swapPorts] using h.symm
        by_cases hkj : k = j
        · subst k; simpa [swapPorts] using h
        simp [swapPorts, Equiv.swap_apply_of_ne_of_ne hka hkj]
      · rfl
    have h2 : swapPorts a i (swapPorts i j x) = swapPorts i j x := by
      apply Prod.ext
      · funext k
        by_cases hka : k = a
        · subst k
          simpa [swapPorts, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hai haj] using h.symm
        by_cases hki : k = i
        · subst k
          simpa [swapPorts, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hai haj] using h
        simp [swapPorts, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hka hki]
      · rfl
    have h3 : swapPorts a j (swapPorts i j x) = swapPorts a i x := by
      apply Prod.ext
      · funext k
        by_cases hka : k = a
        · subst k; simp [swapPorts, Function.comp_apply]
        by_cases hki : k = i
        · subst k
          simpa [swapPorts, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hai.symm hij] using h.symm
        by_cases hkj : k = j
        · subst k
          simpa [swapPorts, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hai haj,
            Equiv.swap_apply_of_ne_of_ne haj.symm hij.symm] using h
        simp [swapPorts, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hka hki,
          Equiv.swap_apply_of_ne_of_ne hki hkj, Equiv.swap_apply_of_ne_of_ne hka hkj]
      · rfl
    rw [h1, h2, h3]
    abel
  · have h1 : swapPorts i j x = x := by
      apply Prod.ext
      · funext k
        by_cases hki : k = i
        · subst k; simpa [swapPorts] using h.symm
        by_cases hkj : k = j
        · subst k; simpa [swapPorts] using h
        simp [swapPorts, Equiv.swap_apply_of_ne_of_ne hki hkj]
      · rfl
    rw [h1]
    abel

private theorem transposedSwap_square (n : ℕ) (a : Fin (n + 1)) :
    transposedSwap 2 (n + 1) a * transposedSwap 2 (n + 1) a =
      (2 : ℂ) • transposedSwap 2 (n + 1) a := by
  rw [← bellEmbedding_mul_adjoint]
  let W := bellEmbedding 2 n a
  change W * Wᴴ * (W * Wᴴ) = (2 : ℂ) • (W * Wᴴ)
  calc
    _ = W * (Wᴴ * W) * Wᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [adjoint_mul_bellEmbedding, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      norm_num

private theorem transposedSwap_mulVec_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (v : Alice 2 N → ℂ) (x : Alice 2 N) :
    (transposedSwap 2 N i *ᵥ (transposedSwap 2 N j *ᵥ v)) x =
      (transposedSwap 2 N j *ᵥ v) (swapPorts i j x) := by
  rw [Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, transposedSwap_mul_of_ne hij]

private theorem transposedSwap_mulVec_lift (n : ℕ) (a i : Fin (n + 1))
    (hi : i ≠ a) (f : Spectators 2 n → ℂ) (x : Alice 2 (n + 1)) :
    (transposedSwap 2 (n + 1) i *ᵥ (bellEmbedding 2 n a *ᵥ f)) x =
      (bellEmbedding 2 n a *ᵥ f) (swapPorts i a x) := by
  let v := bellEmbedding 2 n a *ᵥ f
  have ha : transposedSwap 2 (n + 1) a *ᵥ v = (2 : ℂ) • v := by
    rw [← bellEmbedding_mul_adjoint]
    simp only [v, Matrix.mulVec_mulVec, Matrix.mul_assoc, adjoint_mul_bellEmbedding,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec, Nat.cast_ofNat]
  have h := transposedSwap_mulVec_of_ne hi v x
  rw [ha, Matrix.mulVec_smul] at h
  have ht : (2 : ℂ) ≠ 0 := by norm_num
  exact mul_left_cancel₀ ht h

/-! The shifted Johnson matrix and its characteristic polynomial. -/

private abbrev Layer (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

private theorem layer_card (n k : ℕ) : Fintype.card (Layer n k) = n.choose k := by
  calc
    _ = ((Finset.univ : Finset (Fin n)).powersetCard k).card :=
      (Fintype.card_congr (Equiv.subtypeEquivRight (fun s : Finset (Fin n) =>
        (show s.card = k ↔ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k by simp)))).trans
          (Fintype.card_coe _)
    _ = _ := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private def inclusion (n k : ℕ) : Matrix (Layer n (k + 1)) (Layer n k) ℂ :=
  fun x y => if y.val ⊆ x.val then 1 else 0

private def johnson (n k : ℕ) : Matrix (Layer n k) (Layer n k) ℂ :=
  fun x y => if x = y then -(k : ℂ) * ((n : ℂ) - k)
    else if (x.val ∩ y.val).card + 1 = k then 1 else 0

private theorem johnson_hermitian (n k : ℕ) : (johnson n k).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro x y
  by_cases hxy : x = y
  · subst y; simp [johnson]
  · by_cases h : (x.val ∩ y.val).card + 1 = k <;>
      simp [johnson, hxy, Ne.symm hxy, Finset.inter_comm y.val x.val, h]

private theorem binomial_cases (k l : ℕ) (h : l < k + 1) :
    l.choose k = if l + 1 = k + 1 then 1 else 0 := by
  split
  · have : l = k := by omega
    simp [this]
  · exact Nat.choose_eq_zero_of_lt (by omega)

private theorem inclusion_mul_adjoint (n k : ℕ) :
    inclusion n k * (inclusion n k)ᴴ = johnson n (k + 1) +
      Matrix.scalar _ (((k : ℂ) + 1) * ((n : ℂ) - k)) := by
  ext x y
  rw [Matrix.mul_apply]
  have hentry (s : Layer n k) :
      inclusion n k x s * (inclusion n k)ᴴ s y =
        if s.val ⊆ x.val ∩ y.val then 1 else 0 := by
    simp only [inclusion, Matrix.conjTranspose_apply, Finset.subset_inter_iff]
    split_ifs <;> simp_all
  simp_rw [hentry]
  rw [← Finset.sum_subtype (p := fun s : Finset (Fin n) => s.card = k)
    ((Finset.univ : Finset (Fin n)).powersetCard k) (fun s => by simp)
    (fun s => if s ⊆ x.val ∩ y.val then (1 : ℂ) else 0)]
  rw [Finset.sum_boole]
  have hf : ((Finset.univ : Finset (Fin n)).powersetCard k).filter (· ⊆ x.val ∩ y.val) =
      (x.val ∩ y.val).powersetCard k := by
    ext s
    simp [Finset.mem_powersetCard, and_comm]
  rw [hf, Finset.card_powersetCard]
  by_cases hxy : x = y
  · subst y
    simp [johnson, Matrix.scalar_apply, x.property]
    ring
  · have hi : (x.val ∩ y.val).card < k + 1 := by
      apply lt_of_le_of_ne (by simpa only [x.property] using Finset.card_le_card (Finset.inter_subset_left : x.val ∩ y.val ⊆ x.val))
      intro h
      have ex := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (h.trans x.property.symm).ge
      have ey := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (h.trans y.property.symm).ge
      exact hxy (Subtype.ext (ex.symm.trans ey))
    rw [binomial_cases k _ hi]
    by_cases h : (x.val ∩ y.val).card + 1 = k + 1 <;> simp [johnson, Matrix.scalar_apply, hxy, h]

private theorem adjoint_mul_inclusion (n k : ℕ) (hk : k < n) :
    (inclusion n k)ᴴ * inclusion n k = johnson n k +
      Matrix.scalar _ (((k : ℂ) + 1) * ((n : ℂ) - k)) := by
  ext x y
  rw [Matrix.mul_apply]
  have hentry (s : Layer n (k + 1)) :
      (inclusion n k)ᴴ x s * inclusion n k s y =
        if x.val ∪ y.val ⊆ s.val then 1 else 0 := by
    simp only [inclusion, Matrix.conjTranspose_apply, Finset.union_subset_iff]
    split_ifs <;> simp_all
  simp_rw [hentry]
  rw [← Finset.sum_subtype (p := fun s : Finset (Fin n) => s.card = k + 1)
    ((Finset.univ : Finset (Fin n)).powersetCard (k + 1)) (fun s => by simp)
    (fun s => if x.val ∪ y.val ⊆ s then (1 : ℂ) else 0)]
  rw [Finset.sum_boole]
  by_cases h : (x.val ∪ y.val).card ≤ k + 1
  · rw [Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ _) h]
    by_cases hxy : x = y
    · subst y
      simp [johnson, Matrix.scalar_apply, x.property, Nat.cast_sub hk.le]
      ring
    · have hcard := Finset.card_union_add_card_inter x.val y.val
      rw [x.property, y.property] at hcard
      have hku : k ≤ (x.val ∪ y.val).card := by
        simpa only [x.property] using Finset.card_le_card (Finset.subset_union_left : x.val ⊆ x.val ∪ y.val)
      have huneq : (x.val ∪ y.val).card ≠ k := by
        intro he
        have ex := Finset.eq_of_subset_of_card_le Finset.subset_union_left (he.trans x.property.symm).le
        have ey := Finset.eq_of_subset_of_card_le Finset.subset_union_right (he.trans y.property.symm).le
        exact hxy (Subtype.ext (ex.trans ey.symm))
      have hu : (x.val ∪ y.val).card = k + 1 := by omega
      have hi : (x.val ∩ y.val).card + 1 = k := by omega
      simp [johnson, Matrix.scalar_apply, hxy, hi, hu]
  · have he : ((Finset.univ : Finset (Fin n)).powersetCard (k + 1)).filter (x.val ∪ y.val ⊆ ·) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hs
      exact h (hs.1.2 ▸ Finset.card_le_card hs.2)
    have hcard := Finset.card_union_add_card_inter x.val y.val
    rw [x.property, y.property] at hcard
    have hxy : x ≠ y := by
      rintro rfl
      exact h (by simp [x.property])
    have hi : (x.val ∩ y.val).card + 1 ≠ k := by omega
    simp [he, johnson, Matrix.scalar_apply, hxy, hi]

private def johnsonMult (n l : ℕ) : ℕ :=
  n.choose l - if l = 0 then 0 else n.choose (l - 1)

open Polynomial in
private theorem johnson_charpoly (n k : ℕ) (hk : k ≤ n / 2) :
    (johnson n k).charpoly = ∏ l ∈ Finset.range (k + 1),
      (X + C ((l : ℂ) * ((n : ℂ) + 1 - l))) ^ johnsonMult n l := by
  induction k with
  | zero =>
    have hA : johnson n 0 = 0 := by
      ext x y
      have hx : x = y := Subtype.ext ((Finset.card_eq_zero.mp x.property).trans
        (Finset.card_eq_zero.mp y.property).symm)
      simp [johnson, hx]
    rw [hA, Matrix.charpoly_zero, layer_card]
    simp [johnsonMult]
  | succ k ih =>
    have hkn : k < n := by omega
    have hle : Fintype.card (Layer n k) ≤ Fintype.card (Layer n (k + 1)) := by
      rw [layer_card, layer_card]
      exact Nat.choose_le_succ_of_lt_half_left (by omega)
    let c : ℂ := ((k : ℂ) + 1) * ((n : ℂ) - k)
    have h₁ : johnson n (k + 1) = inclusion n k * (inclusion n k)ᴴ - Matrix.scalar _ c := by
      rw [inclusion_mul_adjoint, add_sub_cancel_right]
    have h₂ : johnson n k = (inclusion n k)ᴴ * inclusion n k - Matrix.scalar _ c := by
      rw [adjoint_mul_inclusion n k hkn, add_sub_cancel_right]
    rw [h₁, Matrix.charpoly_sub_scalar, Matrix.charpoly_mul_comm_of_le _ _ hle,
      mul_comp, pow_comp, X_comp, ← Matrix.charpoly_sub_scalar, ← h₂, ih (by omega),
      layer_card, layer_card]
    conv_rhs => rw [show k + 1 + 1 = (k + 1).succ from rfl, Finset.prod_range_succ]
    have hc : c = ((k + 1 : ℕ) : ℂ) * ((n : ℂ) + 1 - ((k + 1 : ℕ) : ℂ)) := by
      simp [c]
    simp [hc, johnsonMult, mul_comm]

/-! The first two moments of the Bell sum on a lifted spectator vector. -/

private theorem transposedSwap_triple (N : ℕ) {a i : Fin N} (hai : a ≠ i) :
    transposedSwap 2 N a * transposedSwap 2 N i * transposedSwap 2 N a = transposedSwap 2 N a := by
  ext x y
  rw [Matrix.mul_apply]
  simp_rw [transposedSwap_mul_of_ne hai]
  rw [← Matrix.mul_apply, transposedSwap_mul_of_ne hai.symm, swapPorts_comm i a, swapPorts_cancel]

private def bellSum (N : ℕ) : Matrix (Alice 2 N) (Alice 2 N) ℂ :=
  ∑ i : Fin N, transposedSwap 2 N i

private theorem bellSum_hermitian (n : ℕ) : (bellSum (n + 1)).IsHermitian := by
  apply Matrix.isHermitian_iff_isSelfAdjoint.mpr
  rw [IsSelfAdjoint, bellSum, star_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← bellEmbedding_mul_adjoint, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

private theorem bellSum_compression (n : ℕ) (a : Fin (n + 1)) :
    (bellEmbedding 2 n a)ᴴ * bellSum (n + 1) * bellEmbedding 2 n a =
      ((n : ℂ) + 4) • 1 := by
  let W := bellEmbedding 2 n a
  let B := transposedSwap 2 (n + 1)
  have hw : Wᴴ * W = (2 : ℂ) • 1 := by
    simpa [W] using adjoint_mul_bellEmbedding 2 n a
  have hBa : B a = W * Wᴴ := (bellEmbedding_mul_adjoint 2 n a).symm
  have hdiag : Wᴴ * B a * W = (4 : ℂ) • 1 := by
    rw [hBa, ← Matrix.mul_assoc, Matrix.mul_assoc (Wᴴ * W) Wᴴ W, hw,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hoff (i : Fin (n + 1)) (hi : i ≠ a) : Wᴴ * B i * W = 1 := by
    have h := congrArg (fun M => Wᴴ * M * W) (transposedSwap_triple (n + 1) hi.symm)
    change Wᴴ * (B a * B i * B a) * W = Wᴴ * B a * W at h
    rw [hdiag, hBa] at h
    have ha : Wᴴ * ((W * Wᴴ) * B i * (W * Wᴴ)) * W =
        (Wᴴ * W) * (Wᴴ * B i * W) * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
    rw [ha, hw, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul] at h
    norm_num at h
    exact h
  change Wᴴ * (∑ i, B i) * W = _
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a), hdiag]
  have hone : (∑ i ∈ Finset.univ.erase a, Wᴴ * B i * W) = (n : ℂ) • 1 := by
    rw [Finset.sum_congr rfl (fun i hi => hoff i (Finset.mem_erase.mp hi).1)]
    simp [← Nat.cast_smul_eq_nsmul ℂ]
  rw [hone, add_smul]

private theorem sum_offDiag_flip {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι × ι → ℂ) :
    (∑ p ∈ s.offDiag, F p.swap) = ∑ p ∈ s.offDiag, F p := by
  apply Finset.sum_equiv (Equiv.prodComm ι ι)
  · intro ⟨i, j⟩
    simp [Finset.mem_offDiag, and_left_comm, ne_comm]
  · intro p _
    rfl

private theorem sum_offDiag_fst {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → ℂ) :
    (∑ p ∈ s.offDiag, F p.1) = ((s.card : ℂ) - 1) * ∑ i ∈ s, F i := by
  have h : (∑ p ∈ s ×ˢ s, F p.1) = (∑ i ∈ s, F i) + ∑ p ∈ s.offDiag, F p.1 := by
    rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag s), Finset.sum_diag]
  rw [Finset.sum_product] at h
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h
  rw [sub_mul, one_mul, h]
  ring

private theorem bellSum_lift (n : ℕ) (a : Fin (n + 1)) (f : Spectators 2 n → ℂ)
    (x : Alice 2 (n + 1)) :
    (bellSum (n + 1) *ᵥ (bellEmbedding 2 n a *ᵥ f)) x =
      2 * (bellEmbedding 2 n a *ᵥ f) x +
        ∑ i ∈ Finset.univ.erase a, (bellEmbedding 2 n a *ᵥ f) (swapPorts i a x) := by
  let W := bellEmbedding 2 n a
  let v := W *ᵥ f
  have ha : transposedSwap 2 (n + 1) a *ᵥ v = (2 : ℂ) • v := by
    rw [← bellEmbedding_mul_adjoint]
    simp only [v, W, Matrix.mulVec_mulVec, Matrix.mul_assoc, adjoint_mul_bellEmbedding,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec, Nat.cast_ofNat]
  rw [bellSum, Matrix.sum_mulVec, Finset.sum_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  change _ + (transposedSwap 2 (n + 1) a *ᵥ v) x = _
  rw [ha, Pi.smul_apply, smul_eq_mul, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact transposedSwap_mulVec_lift n a i (Finset.mem_erase.mp hi).1 f x

private theorem bellSum_squared_lift (n : ℕ) (a : Fin (n + 1)) (f : Spectators 2 n → ℂ)
    (x : Alice 2 (n + 1)) :
    let v := bellEmbedding 2 n a *ᵥ f
    let S := bellSum (n + 1)
    (S *ᵥ (S *ᵥ v)) x = ((n : ℂ) + 3) * (S *ᵥ v) x - ((n : ℂ) + 2) * v x +
      (∑ p ∈ (Finset.univ.erase a).offDiag, (v (swapPorts p.1 p.2 x) - v x)) / 2 := by
  dsimp only
  let I := Finset.univ.erase a
  let W := bellEmbedding 2 n a
  let v := W *ᵥ f
  let B := transposedSwap 2 (n + 1)
  let S := bellSum (n + 1)
  let F := fun p : Fin (n + 1) × Fin (n + 1) => (B p.1 *ᵥ (B p.2 *ᵥ v)) x
  let s := fun i => v (swapPorts i a x)
  have hI : I.card = n := by simp [I]
  have ha : B a *ᵥ v = (2 : ℂ) • v := by
    change transposedSwap 2 (n + 1) a *ᵥ v = _
    rw [← bellEmbedding_mul_adjoint]
    simp only [v, W, Matrix.mulVec_mulVec, Matrix.mul_assoc, adjoint_mul_bellEmbedding,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec, Nat.cast_ofNat]
  have hdiag (i : Fin (n + 1)) : F (i, i) = 2 * (B i *ᵥ v) x := by
    dsimp [F, B]
    rw [Matrix.mulVec_mulVec, transposedSwap_square, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  have hia (i : Fin (n + 1)) (hi : i ∈ I) : F (i, a) = 2 * s i := by
    change (B i *ᵥ (B a *ᵥ v)) x = _
    rw [ha, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      transposedSwap_mulVec_lift n a i (Finset.mem_erase.mp hi).1 f x]
  have hai (i : Fin (n + 1)) (hi : i ∈ I) : F (a, i) = v x := by
    change (B a *ᵥ (B i *ᵥ v)) x = _
    have hi' := (Finset.mem_erase.mp hi).1
    rw [transposedSwap_mulVec_of_ne hi'.symm,
      transposedSwap_mulVec_lift n a i hi' f,
      swapPorts_comm a i, swapPorts_cancel]
  have haa : F (a, a) = 4 * v x := by
    rw [hdiag, ha, Pi.smul_apply, smul_eq_mul]
    ring
  have hsum1 : (S *ᵥ v) x = 2 * v x + ∑ i ∈ I, s i := bellSum_lift n a f x
  have hpair (p : Fin (n + 1) × Fin (n + 1)) (hp : p ∈ I.offDiag) :
      F p + F p.swap = s p.1 + s p.2 + (v (swapPorts p.1 p.2 x) - v x) := by
    rcases p with ⟨i,j⟩
    obtain ⟨hi,hj,hij⟩ := Finset.mem_offDiag.mp hp
    have hi' := (Finset.mem_erase.mp hi).1
    have hj' := (Finset.mem_erase.mp hj).1
    change (B i *ᵥ (B j *ᵥ v)) x + (B j *ᵥ (B i *ᵥ v)) x = _
    rw [transposedSwap_mulVec_of_ne hij, transposedSwap_mulVec_of_ne hij.symm,
      transposedSwap_mulVec_lift n a j hj' f, transposedSwap_mulVec_lift n a i hi' f,
      swapPorts_comm j i, swapPorts_comm j a, swapPorts_comm i a]
    simpa only [s, swapPorts_comm i a, swapPorts_comm j a, add_sub_assoc] using
      permuted_row_pair a i j hi'.symm hj'.symm hij x v
  have hpairs :
      2 * (∑ p ∈ I.offDiag, F p) =
        2 * (((n : ℂ) - 1) * ∑ i ∈ I, s i) + ∑ p ∈ I.offDiag, (v (swapPorts p.1 p.2 x) - v x) := by
    calc
      _ = (∑ p ∈ I.offDiag, F p) + ∑ p ∈ I.offDiag, F p.swap := by
        rw [sum_offDiag_flip I F, two_mul]
      _ = _ := ?_
    rw [← Finset.sum_add_distrib]
    have h := Finset.sum_congr rfl hpair
    rw [h, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_offDiag_fst,
      show (∑ p ∈ I.offDiag, s p.2) = ∑ p ∈ I.offDiag, s p.1 from
        sum_offDiag_flip I (fun p => s p.1), sum_offDiag_fst, hI, two_mul]
  have hS2 : (S *ᵥ (S *ᵥ v)) x = ∑ i, ∑ j, F (i,j) := by
    simp only [S, bellSum, Matrix.sum_mulVec, Matrix.mulVec_sum, Finset.sum_apply, F, B]
    rw [Finset.sum_comm]
  have hdiagI : (∑ p ∈ I.diag, F p) = 2 * ∑ i ∈ I, s i := by
    rw [Finset.sum_diag, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hdiag, transposedSwap_mulVec_lift n a i (Finset.mem_erase.mp hi).1 f x]
  have hIsum : (∑ i ∈ I, ∑ j ∈ I, F (i,j)) = 2 * (∑ i ∈ I, s i) + ∑ p ∈ I.offDiag, F p := by
    rw [← Finset.sum_product', ← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag I), hdiagI]
  have hIa : (∑ i ∈ I, F (i,a)) = 2 * ∑ i ∈ I, s i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hia
  have haI : (∑ i ∈ I, F (a,i)) = (n : ℂ) * v x := by
    rw [Finset.sum_congr rfl hai, Finset.sum_const, nsmul_eq_mul, hI]
  rw [hS2, ← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  have hpart (i : Fin (n + 1)) : (∑ j ∈ I, F (i,j)) + F (i,a) = ∑ j, F (i,j) :=
    Finset.sum_erase_add _ _ (Finset.mem_univ a)
  simp_rw [← hpart]
  rw [Finset.sum_add_distrib, hIsum, hIa, haI, haa, hsum1]
  linear_combination hpairs / 2

/-! On a Hamming weight layer, spectator exchanges act by the shifted Johnson matrix. -/

private def swapLayer {n k : ℕ} (i j : Fin n) (s : Layer n k) : Layer n k :=
  ⟨s.val.map (Equiv.swap i j).toEmbedding, by simpa using s.property⟩

private theorem mem_swapLayer {n k : ℕ} (i j z : Fin n) (s : Layer n k) :
    z ∈ (swapLayer i j s).val ↔ Equiv.swap i j z ∈ s.val := by
  exact Finset.mem_map_equiv

private theorem swapLayer_comm {n k : ℕ} (i j : Fin n) (s : Layer n k) :
    swapLayer i j s = swapLayer j i s := by
  simp only [swapLayer, Equiv.swap_comm i j]

private theorem swapLayer_of_same {n k : ℕ} (i j : Fin n) (s : Layer n k)
    (h : i ∈ s.val ↔ j ∈ s.val) : swapLayer i j s = s := by
  apply Subtype.ext
  ext z
  rw [mem_swapLayer]
  by_cases hzi : z = i
  · subst z; simpa using h.symm
  by_cases hzj : z = j
  · subst z; simpa using h
  rw [Equiv.swap_apply_of_ne_of_ne hzi hzj]

private theorem swapLayer_erase_insert {n k : ℕ} (i j : Fin n) (s : Layer n k)
    (hi : i ∈ s.val) (hj : j ∉ s.val) : (swapLayer i j s).val = insert j (s.val.erase i) := by
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  ext z
  rw [mem_swapLayer]
  by_cases hzi : z = i
  · subst z; simp [hj, hij]
  by_cases hzj : z = j
  · subst z; simp [hi]
  simp [Equiv.swap_apply_of_ne_of_ne hzi hzj, hzi, hzj]

private theorem swapLayer_differences {n k : ℕ} (i j : Fin n) (s : Layer n k)
    (hi : i ∈ s.val) (hj : j ∉ s.val) :
    s.val \ (swapLayer i j s).val = {i} ∧ (swapLayer i j s).val \ s.val = {j} := by
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  rw [swapLayer_erase_insert i j s hi hj]
  constructor <;> ext z <;> by_cases hz : z = i <;> by_cases hz' : z = j <;>
    simp_all

private theorem swapLayer_neighbors {n k : ℕ} (s : Layer n k) (g : Layer n k → ℂ) :
    (∑ p ∈ s.val ×ˢ s.valᶜ, g (swapLayer p.1 p.2 s)) =
      ∑ t ∈ Finset.univ.filter (fun t : Layer n k => (s.val ∩ t.val).card + 1 = k), g t := by
  refine Finset.sum_bij (fun p _ => swapLayer p.1 p.2 s) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
    have h := (swapLayer_differences p.1 p.2 s hi (Finset.mem_compl.mp hj)).1
    have hcard := Finset.card_sdiff_add_card_inter s.val (swapLayer p.1 p.2 s).val
    rw [h, Finset.card_singleton, s.property] at hcard
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  · intro p hp q hq h
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
    obtain ⟨h1, h2⟩ := swapLayer_differences p.1 p.2 s hp1 (Finset.mem_compl.mp hp2)
    obtain ⟨h3, h4⟩ := swapLayer_differences q.1 q.2 s hq1 (Finset.mem_compl.mp hq2)
    rw [h] at h1 h2
    exact Prod.ext (Finset.singleton_injective (h1.symm.trans h3))
      (Finset.singleton_injective (h2.symm.trans h4))
  · intro t ht
    have h := (Finset.mem_filter.mp ht).2
    have h1 := Finset.card_sdiff_add_card_inter s.val t.val
    have h2 := Finset.card_sdiff_add_card_inter t.val s.val
    rw [s.property] at h1
    rw [t.property, Finset.inter_comm] at h2
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (show (s.val \ t.val).card = 1 by omega)
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show (t.val \ s.val).card = 1 by omega)
    have hi' : i ∈ s.val \ t.val := by rw [hi]; simp
    have hj' : j ∈ t.val \ s.val := by rw [hj]; simp
    refine ⟨(i,j), Finset.mem_product.mpr ⟨(Finset.mem_sdiff.mp hi').1,
        Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj').2⟩, ?_⟩
    apply Subtype.ext
    rw [swapLayer_erase_insert i j s (Finset.mem_sdiff.mp hi').1 (Finset.mem_sdiff.mp hj').2]
    ext z
    have hz1 : z ∈ s.val ∧ z ∉ t.val ↔ z = i := by
      simpa using (show z ∈ s.val \ t.val ↔ z ∈ ({i} : Finset (Fin n)) by rw [hi])
    have hz2 : z ∈ t.val ∧ z ∉ s.val ↔ z = j := by
      simpa using (show z ∈ t.val \ s.val ↔ z ∈ ({j} : Finset (Fin n)) by rw [hj])
    simp only [Finset.mem_insert, Finset.mem_erase]
    tauto

private theorem johnson_mulVec (n k : ℕ) (s : Layer n k) (g : Layer n k → ℂ) :
    (johnson n k *ᵥ g) s =
      (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (g (swapLayer p.1 p.2 s) - g s)) / 2 := by
  let F : Fin n × Fin n → ℂ := fun p => g (swapLayer p.1 p.2 s) - g s
  let I : Finset (Fin n) := s.val
  have hu : I ∪ Iᶜ = Finset.univ := by simp
  have hd : Disjoint I Iᶜ := disjoint_compl_right
  have hD : (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, F p) = 2 * ∑ p ∈ I ×ˢ Iᶜ, F p := by
    rw [← hu, Finset.offDiag_union hd]
    have hleft : (∑ p ∈ I.offDiag, F p) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      obtain ⟨h1,h2,_⟩ := Finset.mem_offDiag.mp hp
      simp [F, swapLayer_of_same p.1 p.2 s (iff_of_true h1 h2)]
    have hright : (∑ p ∈ (Iᶜ).offDiag, F p) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      obtain ⟨h1,h2,_⟩ := Finset.mem_offDiag.mp hp
      simp [F, swapLayer_of_same p.1 p.2 s (iff_of_false (Finset.mem_compl.mp h1) (Finset.mem_compl.mp h2))]
    have hflip : (∑ p ∈ Iᶜ ×ˢ I, F p) = ∑ p ∈ I ×ˢ Iᶜ, F p := by
      apply Finset.sum_equiv (Equiv.prodComm (Fin n) (Fin n))
      · intro ⟨i,j⟩; simp [Finset.mem_product, and_comm]
      · intro p _; simp only [F, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, swapLayer_comm p.1 p.2]
    have d₁ : Disjoint I.offDiag (Iᶜ).offDiag := by
      simp [Finset.disjoint_left, Finset.mem_offDiag]; grind
    have d₂ : Disjoint (I.offDiag ∪ (Iᶜ).offDiag) (I ×ˢ Iᶜ) := by
      simp [Finset.disjoint_left, Finset.mem_offDiag, Finset.mem_product]; grind
    have d₃ : Disjoint (I.offDiag ∪ (Iᶜ).offDiag ∪ I ×ˢ Iᶜ) (Iᶜ ×ˢ I) := by
      simp [Finset.disjoint_left, Finset.mem_offDiag, Finset.mem_product]; grind
    rw [Finset.sum_union d₃, Finset.sum_union d₂, Finset.sum_union d₁, hleft, hright, hflip,
      zero_add, zero_add, two_mul]
  change (johnson n k *ᵥ g) s = (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, F p) / 2
  rw [hD, mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
  simp only [F, Finset.sum_sub_distrib, I, swapLayer_neighbors, Finset.sum_const,
    nsmul_eq_mul, Finset.card_product, s.property, Finset.card_compl, Fintype.card_fin]
  have hk : k ≤ n := by simpa [s.property] using Finset.card_le_univ s.val
  rw [Nat.cast_mul, Nat.cast_sub hk, Finset.sum_filter, Matrix.mulVec, dotProduct]
  have hentry (t : Layer n k) :
      johnson n k s t * g t = (if (s.val ∩ t.val).card + 1 = k then g t else 0) -
        if s = t then (k : ℂ) * ((n : ℂ) - k) * g s else 0 := by
    by_cases h : s = t
    · subst t; simp [johnson, s.property]
    · by_cases hi : (s.val ∩ t.val).card + 1 = k <;> simp [johnson, h, hi]
  simp_rw [hentry, Finset.sum_sub_distrib]
  simp

/-! The trace in terms of the two compressed inverse powers. -/

private theorem overlap_trace_of_compressions {ι κ ν : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (W : Matrix ι κ ℂ) (R : Matrix ι ι ℂ) (hR : R.IsHermitian) (U : Matrix κ ν ℂ)
    (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (c q : ν → ℝ) (hq : ∀ i, 0 < q i)
    (hc : Wᴴ * R * W * U = U * Matrix.diagonal (fun i => (c i : ℂ)))
    (hg : Wᴴ * (R * R) * W * U = U * Matrix.diagonal (fun i => (q i : ℂ))) :
    (positiveRoot ((R * W) * (R * W)ᴴ) * (W * Wᴴ)).trace =
      ∑ i, ((c i ^ 2 / Real.sqrt (q i) : ℝ) : ℂ) := by
  let Dc := Matrix.diagonal (fun i => (c i : ℂ))
  let Dq := Matrix.diagonal (fun i => (q i : ℂ))
  let d := fun i => ((Real.sqrt (q i))⁻¹ : ℝ)
  let Dd := Matrix.diagonal (fun i => (d i : ℂ))
  let D := U * Dd * Uᴴ
  let X := R * W
  have hxdef : X = R * W := rfl
  have hX : Xᴴ = Wᴴ * R := by rw [hxdef, Matrix.conjTranspose_mul, hR.eq]
  have hDd : Dd.PosSemidef := Matrix.PosSemidef.diagonal (fun i => by
    change 0 ≤ (d i : ℂ)
    exact_mod_cast (inv_nonneg.mpr (Real.sqrt_nonneg (q i))))
  have hD : D.PosSemidef := hDd.mul_mul_conjTranspose_same U
  have hc' : Wᴴ * R * W = U * Dc * Uᴴ := by
    rw [← hc, Matrix.mul_assoc _ U Uᴴ, hU', Matrix.mul_one]
  have hg' : Xᴴ * X = U * Dq * Uᴴ := by
    rw [hX, hxdef, show Wᴴ * R * (R * W) = Wᴴ * (R * R) * W by simp only [Matrix.mul_assoc],
      ← hg, Matrix.mul_assoc _ U Uᴴ, hU', Matrix.mul_one]
  have hmul (A B : Matrix ν ν ℂ) :
      (U * A * Uᴴ) * (U * B * Uᴴ) = U * (A * B) * Uᴴ := by
    calc
      _ = U * A * (Uᴴ * U) * B * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc U A B]
  have hdiag : Dd * Dq * Dd = 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    have hsq := Real.sq_sqrt (hq i).le
    have hne := (Real.sqrt_pos.mpr (hq i)).ne'
    change (d i : ℂ) * (q i : ℂ) * (d i : ℂ) = (1 : ℂ)
    norm_cast
    dsimp [d]
    have hrepl := congrArg (fun y : ℝ => (Real.sqrt (q i))⁻¹ * y * (Real.sqrt (q i))⁻¹) hsq.symm
    rw [hrepl]
    field_simp
  have hGram : D * (Xᴴ * X) * D = 1 := by
    rw [hg']
    change (U * Dd * Uᴴ) * (U * Dq * Uᴴ) * (U * Dd * Uᴴ) = 1
    rw [hmul, hmul, hdiag, Matrix.mul_one, hU']
  rw [positiveRoot_rectangular X hD hGram]
  calc
    (X * D * Xᴴ * (W * Wᴴ)).trace = (D * (Wᴴ * R * W) * (Wᴴ * R * W)).trace := by
      rw [show X * D * Xᴴ * (W * Wᴴ) = X * (D * Xᴴ * W * Wᴴ) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, hX, hxdef]
      congr 1
      simp only [Matrix.mul_assoc]
    _ = (U * (Dd * Dc * Dc) * Uᴴ).trace := by
      rw [hc']
      change ((U * Dd * Uᴴ) * (U * Dc * Uᴴ) * (U * Dc * Uᴴ)).trace = _
      rw [hmul, hmul]
    _ = _ := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
      simp only [Dd, Dc, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      apply Finset.sum_congr rfl
      intro i _
      simp [d, div_eq_mul_inv, mul_comm, pow_two, mul_assoc]

private theorem inverseRoot_pos_scale {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (s : ℝ) (hs : 0 < s) :
    cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (s • A) =
      (Real.sqrt s)⁻¹ • cfc (fun x : ℝ => (Real.sqrt x)⁻¹) A := by
  have hfin : (spectrum ℝ A).Finite := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  let f := fun x : ℝ => (Real.sqrt x)⁻¹
  have hcont : ContinuousOn f ((s * ·) '' spectrum ℝ A) := (hfin.image _).continuousOn f
  rw [← cfc_comp_const_mul s f A hcont hA.isSelfAdjoint]
  calc
    _ = cfc (fun x => (Real.sqrt s)⁻¹ * f x) A := by
      apply cfc_congr
      intro x _
      simp [f, Real.sqrt_mul hs.le, mul_inv_rev, mul_comm]
    _ = _ := cfc_const_mul _ f A (hf := hfin.continuousOn f)

private theorem supportEffect_as_gram (n : ℕ) (a : Fin (n + 1)) :
    let W := bellEmbedding 2 n a
    let R := cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (bellSum (n + 1))
    supportEffect 2 (n + 1) a = (R * W) * (R * W)ᴴ := by
  dsimp only
  let W := bellEmbedding 2 n a
  let A := bellSum (n + 1)
  let R := cfc (fun x : ℝ => (Real.sqrt x)⁻¹) A
  let s := ((2 : ℝ) ^ (n + 1))⁻¹
  have hs : 0 < s := by dsimp [s]; positivity
  have hsig (i : Fin (n + 1)) : pbtSignal 2 (n + 1) i = s • transposedSwap 2 (n + 1) i := by
    rw [pbtSignal, transposedSwap_eq]
    ext x y
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Nat.add_sub_cancel]
    have hcoef : (s : ℂ) * ((2 : ℕ) : ℂ) = (((2 : ℕ) : ℂ) ^ n)⁻¹ := by
      simp [s, pow_succ, mul_inv_rev]
      ring
    rw [← mul_assoc, hcoef]
  have hsum : signalSum 2 (n + 1) = s • A := by
    simp [signalSum, hsig, A, bellSum, Finset.smul_sum]
  have hroot : inverseRoot 2 (n + 1) = (Real.sqrt s)⁻¹ • R := by
    rw [inverseRoot, hsum, inverseRoot_pos_scale (bellSum_hermitian n) s hs]
  have hR : R.IsHermitian := IsSelfAdjoint.cfc
  rw [supportEffect, hroot, hsig, ← bellEmbedding_mul_adjoint]
  change ((Real.sqrt s)⁻¹ • R) * (s • (W * Wᴴ)) * ((Real.sqrt s)⁻¹ • R) = (R * W) * (R * W)ᴴ
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hsq := Real.mul_self_sqrt hs.le
  have hcoef : (Real.sqrt s)⁻¹ * (s * (Real.sqrt s)⁻¹) = 1 := by
    have hne := (Real.sqrt_pos.mpr hs).ne'
    field_simp
    simpa [pow_two] using hsq.symm
  rw [mul_assoc, hcoef, one_smul, Matrix.conjTranspose_mul, hR.eq]
  simp only [Matrix.mul_assoc]

/-! The joint eigenbasis is assembled from the Hamming weight layers. -/

private def bitsEquiv (n : ℕ) : Spectators 2 n ≃ Finset (Fin n) where
  toFun x := Finset.univ.filter fun i => x i = 1
  invFun s i := if i ∈ s then 1 else 0
  left_inv x := by
    funext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Fin.eq_zero_or_eq_succ (x i) with h | ⟨j,h⟩
    · simp [h]
    · have hj : j = 0 := Subsingleton.elim _ _
      simp [h, hj]
  right_inv s := by
    ext i
    by_cases h : i ∈ s <;> simp [h]

private abbrev LayerIndex (n : ℕ) := Σ k : Fin (n + 1), Layer n k.val

private def weightEquiv (n : ℕ) : Finset (Fin n) ≃ LayerIndex n where
  toFun s := ⟨⟨s.card, by simpa using Nat.lt_succ_of_le (Finset.card_le_univ s)⟩, ⟨s,rfl⟩⟩
  invFun s := s.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨k,hk⟩, s, hs⟩
    change s.card = k at hs
    subst k
    rfl

private def wordEquiv (n : ℕ) : Spectators 2 n ≃ LayerIndex n :=
  (bitsEquiv n).trans (weightEquiv n)

private theorem bitsEquiv_swap (n : ℕ) (i j : Fin n) (x : Spectators 2 n) :
    bitsEquiv n (x ∘ Equiv.swap i j) = (bitsEquiv n x).map (Equiv.swap i j).toEmbedding := by
  ext z
  simp [bitsEquiv, Finset.mem_map_equiv]

private def liftLayer {n : ℕ} (k : Fin (n + 1)) (g : Layer n k.val → ℂ) (x : Spectators 2 n) : ℂ :=
  if h : (bitsEquiv n x).card = k.val then g ⟨bitsEquiv n x, h⟩ else 0

private theorem liftLayer_mulVec {n : ℕ} (k : Fin (n + 1)) (g : Layer n k.val → ℂ)
    (x : Spectators 2 n) :
    (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
      (liftLayer k g (x ∘ Equiv.swap p.1 p.2) - liftLayer k g x)) / 2 =
      liftLayer k (johnson n k.val *ᵥ g) x := by
  by_cases hx : (bitsEquiv n x).card = k.val
  · let s : Layer n k.val := ⟨bitsEquiv n x, hx⟩
    have hswap (i j : Fin n) : liftLayer k g (x ∘ Equiv.swap i j) = g (swapLayer i j s) := by
      unfold liftLayer
      rw [dif_pos (by rw [bitsEquiv_swap, Finset.card_map, hx])]
      congr 1
      exact Subtype.ext (bitsEquiv_swap n i j x)
    simp_rw [hswap]
    rw [show liftLayer k g x = g s by simp [liftLayer, hx, s], ← johnson_mulVec]
    simp [liftLayer, hx, s]
  · have hswap (i j : Fin n) : liftLayer k g (x ∘ Equiv.swap i j) = 0 := by
      unfold liftLayer
      rw [dif_neg (by rw [bitsEquiv_swap, Finset.card_map]; exact hx)]
    simp_rw [hswap]
    simp [liftLayer, hx]

private theorem bellEmbedding_mulVec (n : ℕ) (a : Fin (n + 1)) (f : Spectators 2 n → ℂ)
    (x : Alice 2 (n + 1)) :
    (bellEmbedding 2 n a *ᵥ f) x = if x.1 a = x.2 then f (deletePort a x.1) else 0 := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (deletePort a x.1)]
  · by_cases h : x.1 a = x.2 <;> simp [bellEmbedding, h]
  · intro y _ hy
    simp [bellEmbedding, Ne.symm hy]
  · simp

private theorem deletePort_swap (n : ℕ) (a : Fin (n + 1)) (i j : Fin n) (x : Alice 2 (n + 1)) :
    deletePort a (swapPorts (a.succAbove i) (a.succAbove j) x).1 = deletePort a x.1 ∘ Equiv.swap i j := by
  funext z
  exact congrArg x.1 ((Fin.succAbove_right_injective (p := a)).map_swap i j z).symm

private theorem sum_deleted_offDiag (n : ℕ) (a : Fin (n + 1))
    (F : Fin (n + 1) × Fin (n + 1) → ℂ) :
    (∑ p ∈ (Finset.univ.erase a).offDiag, F p) =
      ∑ z ∈ (Finset.univ : Finset (Fin n)).offDiag, F (a.succAbove z.1, a.succAbove z.2) := by
  symm
  refine Finset.sum_bij (fun z _ => (a.succAbove z.1, a.succAbove z.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    have hn := (Finset.mem_offDiag.mp hz).2.2
    simp [Finset.mem_offDiag, a.succAbove_ne, hn]
  · intro p _ q _ h
    exact Prod.ext ((Fin.succAbove_right_injective (p := a)) (congrArg Prod.fst h))
      ((Fin.succAbove_right_injective (p := a)) (congrArg Prod.snd h))
  · intro p hp
    obtain ⟨h1,h2,hne⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp h1).1
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp h2).1
    refine ⟨(i,j), ?_, Prod.ext hi hj⟩
    have : i ≠ j := by rintro rfl; exact hne (hi.symm.trans hj)
    simp [Finset.mem_offDiag, this]

private theorem bellSum_quadratic_layer (n : ℕ) (a : Fin (n + 1))
    (k : Fin (n + 1)) (g : Layer n k.val → ℂ) (eigen : ℝ)
    (heig : johnson n k.val *ᵥ g = (eigen : ℂ) • g) :
    let v := bellEmbedding 2 n a *ᵥ liftLayer k g
    let S := bellSum (n + 1)
    S *ᵥ (S *ᵥ v) = ((n : ℂ) + 3) • (S *ᵥ v) - ((n : ℂ) + 2 - eigen) • v := by
  dsimp only
  let W := bellEmbedding 2 n a
  let v := W *ᵥ liftLayer k g
  funext x
  rw [bellSum_squared_lift]
  change _ + (∑ p ∈ (Finset.univ.erase a).offDiag, (v (swapPorts p.1 p.2 x) - v x)) / 2 = _
  have hp (i j : Fin n) : (swapPorts (a.succAbove i) (a.succAbove j) x).1 a = x.1 a := by
    simp [swapPorts, Equiv.swap_apply_of_ne_of_ne (a.ne_succAbove i) (a.ne_succAbove j)]
  have hf : (∑ p ∈ (Finset.univ.erase a).offDiag, (v (swapPorts p.1 p.2 x) - v x)) / 2 =
      (eigen : ℂ) * v x := by
    rw [sum_deleted_offDiag]
    dsimp only [v, W]
    have hsnd (i j : Fin n) : (swapPorts (a.succAbove i) (a.succAbove j) x).2 = x.2 := rfl
    simp_rw [bellEmbedding_mulVec, hp, hsnd, deletePort_swap]
    by_cases hx : x.1 a = x.2
    · simp only [if_pos hx]
      rw [liftLayer_mulVec, heig]
      unfold liftLayer
      split <;> simp
    · simp [hx]
  rw [hf]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  ring

private def layerCompl {n k : ℕ} (hk : k ≤ n) : Layer n k ≃ Layer n (n - k) where
  toFun s := ⟨s.valᶜ, by simp [Finset.card_compl, s.property]⟩
  invFun s := ⟨s.valᶜ, by simp [Finset.card_compl, s.property, Nat.sub_sub_self hk]⟩
  left_inv s := Subtype.ext (by simp)
  right_inv s := Subtype.ext (by simp)

private theorem johnson_compl {n k : ℕ} (hk : k ≤ n) :
    Matrix.reindex (layerCompl hk) (layerCompl hk) (johnson n k) = johnson n (n - k) := by
  ext x y
  let e := layerCompl hk
  change johnson n k (e.symm x) (e.symm y) = johnson n (n - k) x y
  have hinj : e.symm x = e.symm y ↔ x = y := e.symm.injective.eq_iff
  by_cases hxy : x = y
  · subst y
    simp [johnson, Nat.cast_sub hk]
    ring
  · have hcard := Finset.card_union_add_card_inter x.val y.val
    have hmax := Finset.card_le_univ (x.val ∪ y.val)
    rw [x.property, y.property] at hcard
    simp only [Fintype.card_fin] at hmax
    have hc : ((e.symm x).val ∩ (e.symm y).val).card = n - (x.val ∪ y.val).card := by
      change (x.valᶜ ∩ y.valᶜ).card = _
      rw [← Finset.compl_union, Finset.card_compl, Fintype.card_fin]
    have hiff : ((e.symm x).val ∩ (e.symm y).val).card + 1 = k ↔
        (x.val ∩ y.val).card + 1 = n - k := by
      rw [hc]
      omega
    simp [johnson, hxy, hinj, hiff]

private def johnsonValue (n l : ℕ) : ℝ := -(l : ℝ) * ((n : ℝ) + 1 - l)

open Polynomial in
private theorem johnson_charpoly_all (n k : ℕ) (hk : k ≤ n) :
    (johnson n k).charpoly = ∏ l ∈ Finset.range (min k (n - k) + 1),
      (X - C (johnsonValue n l : ℂ)) ^ johnsonMult n l := by
  have hsign (l : ℕ) : (X + C ((l : ℂ) * ((n : ℂ) + 1 - l))) = X - C (johnsonValue n l : ℂ) := by
    push_cast [johnsonValue]
    simp [sub_eq_add_neg]
  by_cases h : k ≤ n / 2
  · rw [min_eq_left (by omega), johnson_charpoly n k h]
    simp_rw [hsign]
  · rw [min_eq_right (by omega), ← Matrix.charpoly_reindex (layerCompl hk), johnson_compl,
      johnson_charpoly n (n - k) (by omega)]
    simp_rw [hsign]

private def layerEigenvalue {n : ℕ} (x : LayerIndex n) : ℝ :=
  (johnson_hermitian n x.1.val).eigenvalues x.2

private def layerBasis (n : ℕ) : Matrix (Spectators 2 n) (LayerIndex n) ℂ :=
  (Matrix.blockDiagonal' fun k : Fin (n + 1) =>
    (↑(johnson_hermitian n k.val).eigenvectorUnitary : Matrix (Layer n k.val) (Layer n k.val) ℂ)).submatrix
      (wordEquiv n) id

private theorem layerBasis_unitary (n : ℕ) :
    (layerBasis n)ᴴ * layerBasis n = 1 ∧ layerBasis n * (layerBasis n)ᴴ = 1 := by
  let U (k : Fin (n + 1)) : Matrix (Layer n k.val) (Layer n k.val) ℂ :=
    (johnson_hermitian n k.val).eigenvectorUnitary
  have h₁ (k : Fin (n + 1)) : (U k)ᴴ * U k = 1 :=
    Unitary.coe_star_mul_self (johnson_hermitian n k.val).eigenvectorUnitary
  have h₂ (k : Fin (n + 1)) : U k * (U k)ᴴ = 1 :=
    Unitary.coe_mul_star_self (johnson_hermitian n k.val).eigenvectorUnitary
  let V : Matrix (Spectators 2 n) (LayerIndex n) ℂ :=
    (Matrix.blockDiagonal' U).submatrix (wordEquiv n) id
  change Vᴴ * V = 1 ∧ V * Vᴴ = 1
  dsimp only [V]
  constructor
  · rw [Matrix.conjTranspose_submatrix]
    change ((Matrix.blockDiagonal' U)ᴴ).submatrix (Equiv.refl _) (wordEquiv n) *
      (Matrix.blockDiagonal' U).submatrix (wordEquiv n) (Equiv.refl _) = 1
    rw [Matrix.submatrix_mul_equiv, Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul,
      show (fun k => (U k)ᴴ * U k) = 1 from funext h₁, Matrix.blockDiagonal'_one,
      Matrix.submatrix_one_equiv]
  · rw [Matrix.conjTranspose_submatrix]
    change (Matrix.blockDiagonal' U).submatrix (wordEquiv n) (Equiv.refl _) *
      ((Matrix.blockDiagonal' U)ᴴ).submatrix (Equiv.refl _) (wordEquiv n) = 1
    rw [Matrix.submatrix_mul_equiv, Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul,
      show (fun k => U k * (U k)ᴴ) = 1 from funext h₂, Matrix.blockDiagonal'_one,
      Matrix.submatrix_one_equiv]

private theorem layerBasis_apply (n : ℕ) (x : Spectators 2 n) (i : LayerIndex n) :
    layerBasis n x i = liftLayer i.1 (⇑((johnson_hermitian n i.1.val).eigenvectorBasis i.2)) x := by
  rw [layerBasis, Matrix.submatrix_apply, id_eq]
  by_cases hx : (bitsEquiv n x).card = i.1.val
  · have hrow : wordEquiv n x = ⟨i.1, ⟨bitsEquiv n x, hx⟩⟩ := by
      rcases i with ⟨⟨k,hk⟩, j⟩
      change (bitsEquiv n x).card = k at hx
      subst k
      rfl
    rw [hrow, Matrix.blockDiagonal'_apply_eq, liftLayer, dif_pos hx,
      Matrix.IsHermitian.eigenvectorUnitary_apply]
  · have hk : (wordEquiv n x).1 ≠ i.1 := fun h => hx (congrArg Fin.val h)
    rw [Matrix.blockDiagonal'_apply, dif_neg hk, liftLayer, dif_neg hx]

open Polynomial in
private theorem johnson_roots {n k : ℕ} (hk : k ≤ n) :
    (johnson n k).charpoly.roots = (Finset.range (min k (n - k) + 1)).val.bind
      (fun l => johnsonMult n l • ({(johnsonValue n l : ℂ)} : Multiset ℂ)) := by
  rw [johnson_charpoly_all n k hk, Polynomial.roots_prod]
  · simp only [Polynomial.roots_pow, Polynomial.roots_X_sub_C]
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

private theorem layerEigenvalue_index (n : ℕ) (i : LayerIndex n) :
    ∃ l ≤ min i.1.val (n - i.1.val), layerEigenvalue i = johnsonValue n l := by
  have hk : i.1.val ≤ n := Nat.le_of_lt_succ i.1.isLt
  have hroot : (layerEigenvalue i : ℂ) ∈ (johnson n i.1.val).charpoly.roots := by
    rw [(johnson_hermitian n i.1.val).roots_charpoly_eq_eigenvalues]
    apply Multiset.mem_map.mpr
    exact ⟨i.2, by simp, rfl⟩
  rw [johnson_roots hk, Multiset.mem_bind] at hroot
  obtain ⟨l,hl,he⟩ := hroot
  have hle : l ≤ min i.1.val (n - i.1.val) := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_def.mpr hl))
  exact ⟨l, hle, by exact_mod_cast Multiset.mem_singleton.mp (Multiset.mem_of_mem_nsmul he)⟩

/-! Interpolation at the two roots and the final binomial sum. -/

private def highRoot (n l : ℕ) : ℝ := (n : ℝ) + 2 - l
private def lowRoot (l : ℕ) : ℝ := (l : ℝ) + 1

private def compressionCoeff (n l : ℕ) (f : ℝ → ℝ) : ℝ :=
  let a := highRoot n l
  let b := lowRoot l
  ((a - b + 1) / (a - b)) * f a + ((a - b - 1) / (a - b)) * f b

private def firstCoeff (n l : ℕ) : ℝ := compressionCoeff n l fun x => (Real.sqrt x)⁻¹
private def secondCoeff (n l : ℕ) : ℝ := compressionCoeff n l fun x => (Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹

private theorem low_lt_high (n l : ℕ) (hl : l ≤ n / 2) : lowRoot l < highRoot n l := by
  have h : (2 * l : ℝ) ≤ n := by exact_mod_cast (show 2 * l ≤ n by omega)
  unfold lowRoot highRoot
  linarith

private theorem secondCoeff_eq (n l : ℕ) (hl : l ≤ n / 2) :
    secondCoeff n l = ((n : ℝ) + 2) / (highRoot n l * lowRoot l) := by
  have hb : 0 < lowRoot l := by unfold lowRoot; positivity
  have ha := hb.trans (low_lt_high n l hl)
  have hs (x : ℝ) (hx : 0 ≤ x) : (Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹ = x⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hx]
  unfold secondCoeff compressionCoeff
  dsimp only
  rw [hs _ ha.le, hs _ hb.le]
  simp only [← div_eq_mul_inv]
  rw [matching_spectral_weight _ _ hb (low_lt_high n l hl)]
  congr 1
  unfold highRoot lowRoot
  ring

private theorem compressed_layer (n : ℕ) (a : Fin (n + 1)) (i : LayerIndex n)
    (l : ℕ) (hl : l ≤ n / 2) (he : layerEigenvalue i = johnsonValue n l) (f : ℝ → ℝ) :
    let W := bellEmbedding 2 n a
    let S := bellSum (n + 1)
    let u := fun x => layerBasis n x i
    Wᴴ *ᵥ (cfc f S *ᵥ (W *ᵥ u)) = (compressionCoeff n l f : ℂ) • u := by
  dsimp only
  let W := bellEmbedding 2 n a
  let S := bellSum (n + 1)
  let u := fun x => layerBasis n x i
  let v := W *ᵥ u
  let h := highRoot n l
  let b := lowRoot l
  let m : ℂ := ((h : ℂ) + b + 1) / 2
  have hU : u = liftLayer i.1 (⇑((johnson_hermitian n i.1.val).eigenvectorBasis i.2)) :=
    funext fun x => layerBasis_apply n x i
  have hquad := bellSum_quadratic_layer n a i.1 _ (layerEigenvalue i)
    ((johnson_hermitian n i.1.val).mulVec_eigenvectorBasis i.2)
  rw [← hU, he] at hquad
  change S *ᵥ (S *ᵥ v) = _ at hquad
  have hab : b < h := low_lt_high n l hl
  have hsum : (h : ℂ) + b = (n : ℂ) + 3 := by dsimp [h, b, highRoot, lowRoot]; push_cast; ring
  have hprod : (h * b : ℂ) = (n : ℂ) + 2 - (johnsonValue n l : ℂ) := by
    dsimp [h, b, highRoot, lowRoot, johnsonValue]; push_cast; ring
  have hW : Wᴴ * W = (2 : ℂ) • 1 := by simpa [W] using adjoint_mul_bellEmbedding 2 n a
  have hWu : Wᴴ *ᵥ v = (2 : ℂ) • u := by
    change Wᴴ *ᵥ (W *ᵥ u) = _
    rw [Matrix.mulVec_mulVec, hW, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hmean : Wᴴ *ᵥ (S *ᵥ v) = m • (Wᴴ *ᵥ v) := by
    change Wᴴ *ᵥ (S *ᵥ (W *ᵥ u)) = _
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, bellSum_compression,
      Matrix.smul_mulVec, Matrix.one_mulVec, hWu, smul_smul]
    congr 1
    dsimp [m]
    rw [hsum]
    ring
  change Wᴴ *ᵥ (cfc f S *ᵥ v) = _
  rw [compress_cfc_of_quadratic (bellSum_hermitian n) Wᴴ v h b hab.ne' m
    (by rw [hsum, hprod]; exact hquad) hmean f, hWu, smul_smul]
  congr 1
  unfold compressionCoeff
  push_cast
  have hh : (h : ℂ) - b ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hab.ne'
  change ((f h : ℂ) * ((m - b) / ((h : ℂ) - b)) +
      (f b : ℂ) * (((h : ℂ) - m) / ((h : ℂ) - b))) * 2 =
    (((h : ℂ) - b + 1) / ((h : ℂ) - b)) * (f h : ℂ) +
      (((h : ℂ) - b - 1) / ((h : ℂ) - b)) * (f b : ℂ)
  dsimp only [m]
  field_simp
  ring

private theorem mulBasis_diagonal {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq ν]
    (M : Matrix κ κ ℂ) (U : Matrix κ ν ℂ) (d : ν → ℂ)
    (h : ∀ j, M *ᵥ (fun x => U x j) = d j • (fun x => U x j)) :
    M * U = U * Matrix.diagonal d := by
  ext i j
  rw [Matrix.mul_diagonal]
  have hi := congrFun (h j) i
  change (M * U) i j = _ at hi
  simpa [mul_comm] using hi

private theorem johnsonValue_inj (n : ℕ) :
    Function.Injective (fun l : Fin (n / 2 + 1) => (johnsonValue n l.val : ℂ)) := by
  intro i j he
  have he' : johnsonValue n i.val = johnsonValue n j.val := Complex.ofReal_injective he
  have hi : (2 * i.val : ℝ) ≤ n := by exact_mod_cast (show 2 * i.val ≤ n by omega)
  have hj : (2 * j.val : ℝ) ≤ n := by exact_mod_cast (show 2 * j.val ≤ n by omega)
  have hp : (i.val : ℝ) + j.val < (n : ℝ) + 1 := by linarith
  have heq : ((n : ℝ) + 1 - i.val - j.val) * ((i.val : ℝ) - j.val) = 0 := by
    unfold johnsonValue at he'
    linear_combination -he'
  have h := (mul_eq_zero.mp heq).resolve_left (by linarith : (n : ℝ) + 1 - i.val - j.val ≠ 0)
  exact Fin.ext (by exact_mod_cast sub_eq_zero.mp h)

private theorem sum_layer_eigenvalues (n : ℕ) (k : Fin (n + 1)) (F : ℂ → ℂ) :
    (∑ i : Layer n k.val, F (layerEigenvalue (⟨k,i⟩ : LayerIndex n) : ℂ)) =
      ∑ l ∈ Finset.range (min k.val (n - k.val) + 1),
        (johnsonMult n l : ℂ) * F (johnsonValue n l : ℂ) := by
  have hk := Nat.le_of_lt_succ k.isLt
  calc
    _ = (((johnson n k.val).charpoly.roots).map F).sum := by
      rw [(johnson_hermitian n k.val).roots_charpoly_eq_eigenvalues, Multiset.map_map]
      rfl
    _ = _ := by
      rw [johnson_roots hk, Multiset.map_bind, Multiset.sum_bind]
      simp only [Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton,
        Multiset.sum_singleton, nsmul_eq_mul]
      rfl

private theorem sum_spin_multiplicities (n : ℕ) (F : ℕ → ℂ) :
    (∑ k : Fin (n + 1), ∑ l ∈ Finset.range (min k.val (n - k.val) + 1), F l) =
      ∑ l ∈ Finset.range (n / 2 + 1), ((n + 1 - 2 * l : ℕ) : ℂ) * F l := by
  rw [Fin.sum_univ_eq_sum_range (fun k => ∑ l ∈ Finset.range (min k (n - k) + 1), F l)]
  have hfilter (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      Finset.range (min k (n - k) + 1) =
        (Finset.range (n / 2 + 1)).filter (fun l => l ≤ k ∧ k ≤ n - l) := by
    have hk' := Finset.mem_range.mp hk
    ext l
    simp only [Finset.mem_range, Finset.mem_filter, Nat.lt_succ_iff, le_min_iff]
    omega
  calc
    _ = ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n / 2 + 1),
      if l ≤ k ∧ k ≤ n - l then F l else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [hfilter k hk, Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l hl
      rw [← Finset.sum_filter]
      have hset : (Finset.range (n + 1)).filter (fun k => l ≤ k ∧ k ≤ n - l) =
          Finset.Icc l (n - l) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        omega
      rw [hset, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      congr 2
      have hl' := Finset.mem_range.mp hl
      omega

private theorem johnsonMult_eq (n l : ℕ) (hl : l ≤ n / 2) :
    (johnsonMult n l : ℝ) * ((n : ℝ) + 1) =
      ((n : ℝ) + 1 - 2 * l) * ((n + 1).choose l : ℝ) := by
  cases l with
  | zero => simp [johnsonMult]
  | succ l =>
    have hmon : n.choose l ≤ n.choose (l + 1) := Nat.choose_le_succ_of_lt_half_left (by omega)
    have hle : l + 1 ≤ n + 1 := by omega
    have hPascal : ((n + 1).choose (l + 1) : ℝ) = (n.choose l : ℝ) + (n.choose (l + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ n l
    have h := Nat.choose_mul_succ_eq n (l + 1)
    have hc : (n.choose (l + 1) : ℝ) * ((n : ℝ) + 1) =
        ((n + 1).choose (l + 1) : ℝ) * (((n : ℝ) + 1) - (l + 1)) := by
      exact_mod_cast h
    simp only [johnsonMult, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, Nat.cast_sub hmon, Nat.cast_succ]
    linear_combination 2 * hc + ((n : ℝ) + 1) * hPascal

private def overlapWeight (n l : ℕ) : ℂ :=
  ((firstCoeff n l ^ 2 / Real.sqrt (secondCoeff n l) : ℝ) : ℂ)

private theorem weighted_overlap (n l : ℕ) (hl : l ≤ n / 2) :
    ((n + 1 - 2 * l : ℕ) : ℂ) * ((johnsonMult n l : ℂ) * overlapWeight n l) =
      ((Real.sqrt (((n + 2 : ℝ) - l) * (l + 1 : ℝ) / (n + 2 : ℝ)) *
        qubitBracket (n + 1) l ^ 2 / (n + 1 : ℝ) : ℝ) : ℂ) := by
  let a := highRoot n l
  let b := lowRoot l
  let t : ℝ := (n : ℝ) + 1 - 2 * l
  have hlt := low_lt_high n l hl
  have ht : t = a - b := by dsimp [t, a, b, highRoot, lowRoot]; ring
  have htp : 0 < t := by rw [ht]; exact sub_pos.mpr hlt
  have hb : 0 < b := by dsimp [b, lowRoot]; positivity
  have ha : 0 < a := hb.trans hlt
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hsub : 2 * l ≤ n + 1 := by omega
  have hcast : ((n + 1 - 2 * l : ℕ) : ℝ) = t := by push_cast [Nat.cast_sub hsub, t]; rfl
  have hfirst : firstCoeff n l =
      ((t + 1) / Real.sqrt a + (t - 1) / Real.sqrt b) / t := by
    unfold firstCoeff compressionCoeff
    change ((a - b + 1) / (a - b)) * (Real.sqrt a)⁻¹ +
      ((a - b - 1) / (a - b)) * (Real.sqrt b)⁻¹ = _
    rw [← ht]
    ring
  have hs : (Real.sqrt (secondCoeff n l))⁻¹ = Real.sqrt (a * b / ((n : ℝ) + 2)) := by
    rw [← Real.sqrt_inv, secondCoeff_eq n l hl, inv_div]
  have hmult : (johnsonMult n l : ℝ) = t * ((n + 1).choose l : ℝ) / ((n : ℝ) + 1) :=
    (eq_div_iff hn.ne').2 (johnsonMult_eq n l hl)
  have hbin : ((t + 1) / Real.sqrt a + (t - 1) / Real.sqrt b) ^ 2 *
      ((n + 1).choose l : ℝ) = qubitBracket (n + 1) l ^ 2 := by
    simpa only [t, a, b, highRoot, lowRoot, Nat.cast_succ, add_assoc, one_add_one_eq_two] using
      (binomial_weight (n + 1) l (by omega) (by omega))
  unfold overlapWeight
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [hcast, hmult, hfirst, div_eq_mul_inv _ (Real.sqrt (secondCoeff n l)), hs, ← hbin]
  change _ = Real.sqrt (a * b / ((n : ℝ) + 2)) * _ / ((n : ℝ) + 1)
  field_simp

private theorem qubitOverlap_all (n : ℕ) (a : Fin (n + 1)) :
    (positiveRoot (supportEffect 2 (n + 1) a) * transposedSwap 2 (n + 1) a).trace =
      (qubitOverlapSum n / (n + 1 : ℝ) : ℂ) := by
  let W := bellEmbedding 2 n a
  let S := bellSum (n + 1)
  let f := fun x : ℝ => (Real.sqrt x)⁻¹
  let R := cfc f S
  let U := layerBasis n
  have hS := bellSum_hermitian n
  have hfin : (spectrum ℝ S).Finite := by rw [hS.spectrum_real_eq_range_eigenvalues]; exact Set.finite_range _
  let L₀ : LayerIndex n → ℕ := fun i => (layerEigenvalue_index n i).choose
  have hL₀ (i : LayerIndex n) : L₀ i ≤ n / 2 := by
    have hi := (layerEigenvalue_index n i).choose_spec.1
    change L₀ i ≤ min i.1.val (n - i.1.val) at hi
    rw [le_min_iff] at hi
    have hk := Nat.le_of_lt_succ i.1.isLt
    omega
  let L : LayerIndex n → Fin (n / 2 + 1) := fun i => ⟨L₀ i, Nat.lt_succ_of_le (hL₀ i)⟩
  have he (i : LayerIndex n) : layerEigenvalue i = johnsonValue n (L i).val :=
    (layerEigenvalue_index n i).choose_spec.2
  have hL (i : LayerIndex n) : (L i).val ≤ n / 2 := hL₀ i
  have hci : Wᴴ * R * W * U = U * Matrix.diagonal (fun i => (firstCoeff n (L i).val : ℂ)) := by
    apply mulBasis_diagonal
    intro i
    simp only [← Matrix.mulVec_mulVec]
    exact compressed_layer n a i (L i).val (hL i) (he i) f
  have hqi : Wᴴ * (R * R) * W * U = U * Matrix.diagonal (fun i => (secondCoeff n (L i).val : ℂ)) := by
    apply mulBasis_diagonal
    intro i
    rw [show R * R = cfc (fun x => f x * f x) S from (cfc_mul f f S (hfin.continuousOn f) (hfin.continuousOn f)).symm]
    simp only [← Matrix.mulVec_mulVec]
    exact compressed_layer n a i (L i).val (hL i) (he i) (fun x => f x * f x)
  have hq (i : LayerIndex n) : 0 < secondCoeff n (L i).val := by
    rw [secondCoeff_eq n _ (hL i)]
    have hb : 0 < lowRoot (L i).val := by unfold lowRoot; positivity
    have ha := hb.trans (low_lt_high n _ (hL i))
    positivity
  have hR : R.IsHermitian := IsSelfAdjoint.cfc
  rw [supportEffect_as_gram n a, ← bellEmbedding_mul_adjoint 2 n a]
  change (positiveRoot ((R * W) * (R * W)ᴴ) * (W * Wᴴ)).trace = _
  rw [overlap_trace_of_compressions W R hR U (layerBasis_unitary n).1 (layerBasis_unitary n).2
    _ _ hq hci hqi]
  change (∑ i : LayerIndex n, overlapWeight n (L i).val) = _
  let jVal : Fin (n / 2 + 1) → ℂ := fun l => (johnsonValue n l.val : ℂ)
  let F : ℂ → ℂ := fun z => overlapWeight n (Function.invFun jVal z).val
  have hinv := Function.leftInverse_invFun (johnsonValue_inj n)
  have hF (l : ℕ) (hl : l ≤ n / 2) : F (johnsonValue n l : ℂ) = overlapWeight n l := by
    change overlapWeight n (Function.invFun jVal (jVal ⟨l,Nat.lt_succ_of_le hl⟩)).val = _
    rw [hinv ⟨l,Nat.lt_succ_of_le hl⟩]
  have hFi (i : LayerIndex n) : overlapWeight n (L i).val = F (layerEigenvalue i : ℂ) := by
    rw [he i, hF _ (hL i)]
  simp_rw [hFi, Fintype.sum_sigma, sum_layer_eigenvalues]
  have hterm (k : Fin (n + 1)) :
      (∑ l ∈ Finset.range (min k.val (n - k.val) + 1), (johnsonMult n l : ℂ) * F (johnsonValue n l : ℂ)) =
        ∑ l ∈ Finset.range (min k.val (n - k.val) + 1), (johnsonMult n l : ℂ) * overlapWeight n l := by
    apply Finset.sum_congr rfl
    intro l hl
    have hk := Nat.le_of_lt_succ k.isLt
    have hll := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    rw [le_min_iff] at hll
    have hbound : l ≤ n / 2 := by omega
    rw [hF l hbound]
  simp_rw [hterm]
  rw [sum_spin_multiplicities]
  unfold qubitOverlapSum
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro l hl
  simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_add, Complex.ofReal_one] using
    weighted_overlap n l (Nat.le_of_lt_succ (Finset.mem_range.mp hl))

end QubitOverlap

theorem solution (n : ℕ) (a : Fin (n + 1)) :
    (positiveRoot (supportEffect 2 (n + 1) a) * transposedSwap 2 (n + 1) a).trace =
      (qubitOverlapSum n / (n + 1 : ℝ) : ℂ) :=
  QubitOverlap.qubitOverlap_all n a

