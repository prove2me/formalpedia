-- Prove2me | solution 1 for SampMinEnt.lemma_6_9
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:19.802355+00:00
-- url     : https://prove2.me/submissions/f1a41209-fa55-46ec-8841-c904e1bfa825

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators
import Definitions.hex_cf.hex_80.Def_SampMinEnt_Entropy
import Definitions.hex_1a.hex_59.Def_SampMinEnt_Samplers
import Definitions.hex_15.hex_25.Def_SampMinEnt_Blocks
import Definitions.hex_99.hex_49.Def_SampMinEnt_Splitting
import Definitions.hex_03.hex_06.Def_SampMinEnt_SplitStates

open Matrix SampMinEnt
open scoped ComplexOrder MatrixOrder Kronecker

section Operators

variable {a b d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d]

open scoped Matrix.Norms.L2Operator in
private lemma lam_spec {M : Matrix b b ℂ} (h : M.PosSemidef) (hne : M ≠ 0) :
    0 < lamMax M ∧ M ≤ lamMax M • (1 : Matrix b b ℂ) ∧
      ∀ t : ℝ, M ≤ t • (1 : Matrix b b ℂ) → lamMax M ≤ t := by
  have : Nonempty b := by
    by_contra! he
    exact hne (Subsingleton.elim _ _)
  have hiff (t : ℝ) (ht : 0 ≤ t) : ‖M‖ ≤ t ↔ M ≤ t • (1 : Matrix b b ℂ) := by
    rw [CStarAlgebra.norm_le_iff_le_algebraMap M ht h.nonneg, Algebra.algebraMap_eq_smul_one]
  have hle := (hiff ‖M‖ (norm_nonneg _)).mp le_rfl
  have hmin (t : ℝ) (ht : M ≤ t • (1 : Matrix b b ℂ)) : ‖M‖ ≤ t := by
    have hd := (h.nonneg.trans ht).posSemidef.diag_nonneg (i := Classical.arbitrary b)
    apply (hiff t _).mpr ht
    simpa [Complex.real_smul, Complex.nonneg_iff] using hd
  have hl : lamMax M = ‖M‖ :=
    IsLeast.csInf_eq (s := {t : ℝ | LoewnerLE M (t • (1 : Matrix b b ℂ))})
      ⟨hle, fun t ht => hmin t ht⟩
  rw [hl]
  exact ⟨norm_pos_iff.mpr hne, hle, hmin⟩

private lemma inv_adj (B : Matrix b b ℂ) : (invSqrt B)ᴴ = invSqrt B :=
  (isHermitian_iff_isSelfAdjoint.mpr (IsSelfAdjoint.cfc (R := ℝ))).eq

-- The identities hold on the support, without any invertibility assumption.
private lemma inv_props {B : Matrix b b ℂ} (h : B.PosSemidef) :
    B * invSqrt B * invSqrt B * B = B ∧ invSqrt B * B * invSqrt B ≤ 1 := by
  let f := fun t : ℝ => if 0 < t then (Real.sqrt t)⁻¹ else 0
  let g := fun t : ℝ => t
  have hid : cfc g B = B := cfc_id' ℝ B h.isHermitian.isSelfAdjoint
  have hf : (spectrum ℝ B).Finite := by
    rw [h.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  have mul (u v : ℝ → ℝ) := cfc_mul u v B (hf.continuousOn _) (hf.continuousOn _)
  have hp (x : ℝ) (hx : 0 < x) : f x * x * f x = 1 := by
    dsimp [f]
    rw [if_pos hx, ← Real.sq_sqrt hx.le]
    rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
    have hs := (Real.sqrt_pos.2 hx).ne'
    field_simp
  change B * cfc f B * cfc f B * B = B ∧ cfc f B * B * cfc f B ≤ 1
  constructor
  · calc
      _ = cfc (fun x => g x * f x * f x * g x) B := by
        rw [mul (fun x => g x * f x * f x) g, mul (fun x => g x * f x) f, mul g f, hid]
      _ = cfc g B := by
        apply cfc_congr
        intro x hx
        have hn : 0 ≤ x := spectrum_nonneg_of_nonneg h.nonneg hx
        dsimp [g]
        rcases hn.eq_or_lt with he|he
        · simp [← he]
        · calc
            _ = f x * x * f x * x := by ring
            _ = x := by rw [hp x he, one_mul]
      _ = B := hid
  · calc
      _ = cfc (fun x => f x * g x * f x) B := by
        rw [mul (fun x => f x * g x) f, mul f g, hid]
      _ ≤ 1 := by
        apply cfc_le_one
        intro x hx
        by_cases hpos : 0 < x
        · exact (hp x hpos).le
        · simp [f, hpos]

omit [DecidableEq b] in
private lemma ten_mul (A B : Matrix b b ℂ) :
    idTensor (a := a) A * idTensor B = idTensor (a := a) (A * B) := by
  unfold idTensor
  rw [← mul_kronecker_mul, Matrix.one_mul]

omit [Fintype a] [Fintype b] [DecidableEq b] in
private lemma ten_adj (A : Matrix b b ℂ) :
    (idTensor (a := a) A)ᴴ = idTensor (a := a) Aᴴ := by
  unfold idTensor
  rw [conjTranspose_kronecker, conjTranspose_one]

private lemma ten_le_one {B : Matrix b b ℂ} (h : B ≤ 1) :
    idTensor (a := a) B ≤ 1 := by
  have hh := (PosSemidef.one (n := a) (R := ℂ)).kronecker (Matrix.le_iff.mp h)
  have he : (1 : Matrix a a ℂ) ⊗ₖ (1 - B) = 1 - idTensor (a := a) B := by
    rw [← one_kronecker_one (m := a) (n := b)]
    ext i j
    simp only [idTensor, kroneckerMap_apply, Matrix.sub_apply, mul_sub]
  rw [he] at hh
  exact hh

omit [Fintype d] [DecidableEq b] in
private lemma ten_apply (T : Matrix b b ℂ) (U : Matrix (a × b) d ℂ) (x : a) (y : b) (z : d) :
    (idTensor (a := a) T * U) (x,y) z = ∑ u, T y u * U (x,u) z := by
  simp [Matrix.mul_apply, idTensor, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]

private def flattenB (U : Matrix (a × b) d ℂ) : Matrix b (a × d) ℂ :=
  Matrix.of fun y p => U (p.1, y) p.2

omit [DecidableEq a] [Fintype b] [DecidableEq b] in
private lemma marg_gram (U : Matrix (a × b) d ℂ) :
    ptraceLeft (U * Uᴴ) = flattenB U * (flattenB U)ᴴ := by
  ext i j
  simp [ptraceLeft, flattenB, Matrix.mul_apply, Fintype.sum_prod_type]

omit [Fintype d] [DecidableEq b] in
private lemma flatten_mul (U : Matrix (a × b) d ℂ) (T : Matrix b b ℂ) :
    flattenB (idTensor (a := a) T * U) = T * flattenB U := by
  ext i p
  exact ten_apply T U p.1 i p.2

omit [DecidableEq a] in
private lemma gram_mul (U : Matrix a d ℂ) (T : Matrix a a ℂ) :
    (T * U) * (T * U)ᴴ = T * (U * Uᴴ) * Tᴴ := by
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq b] in
private lemma marg_mul (U : Matrix (a × b) d ℂ) (T : Matrix b b ℂ) :
    ptraceLeft ((idTensor (a := a) T * U) * (idTensor (a := a) T * U)ᴴ) =
      T * ptraceLeft (U * Uᴴ) * Tᴴ := by
  rw [marg_gram, flatten_mul, gram_mul, marg_gram]

private lemma ten_fix (U : Matrix (a × b) d ℂ) (P : Matrix b b ℂ)
    (h : P * ptraceLeft (U * Uᴴ) = ptraceLeft (U * Uᴴ)) : idTensor (a := a) P * U = U := by
  rw [marg_gram] at h
  have he : (P - 1) * (flattenB U * (flattenB U)ᴴ) = 0 := by
    rw [Matrix.sub_mul, h, Matrix.one_mul, sub_self]
  rw [mul_self_mul_conjTranspose_eq_zero, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero,
    ← flatten_mul] at he
  ext ⟨x,y⟩ z
  exact congrArg (fun M => M y (x,z)) he

omit [DecidableEq a] in
private lemma sandwich_le {M N : Matrix a a ℂ} (h : M ≤ N) (T : Matrix a a ℂ) :
    T * M * Tᴴ ≤ T * N * Tᴴ := by
  have H := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same T
  rw [Matrix.mul_sub, Matrix.sub_mul] at H
  exact H

omit [DecidableEq a] [DecidableEq b] in
private lemma mpos (U : Matrix (a × b) d ℂ) :
    (ptraceLeft (U * Uᴴ)).PosSemidef := by
  rw [marg_gram]
  exact posSemidef_self_mul_conjTranspose _

private lemma cond_spec (U : Matrix (a × b) d ℂ) (hne : U * Uᴴ ≠ 0) :
    let B := ptraceLeft (U * Uᴴ)
    let M := condOp (U * Uᴴ) B
    0 < lamMax M ∧ U * Uᴴ ≤ lamMax M • idTensor (a := a) B ∧
      ∀ t : ℝ, 0 ≤ t → U * Uᴴ ≤ t • idTensor (a := a) B → lamMax M ≤ t := by
  intro B M
  let L := idTensor (a := a) (invSqrt B)
  let W := idTensor (a := a) (B * invSqrt B)
  have hB : B.PosSemidef := mpos U
  obtain ⟨hre, hle⟩ := inv_props hB
  have hl : Lᴴ = L := by unfold L; rw [ten_adj, inv_adj]
  have hm : M = (L * U) * (L * U)ᴴ := by rw [gram_mul, hl]; rfl
  have hw : W * Wᴴ = idTensor (a := a) B := by
    unfold W
    rw [ten_adj, ten_mul, conjTranspose_mul, inv_adj, hB.isHermitian.eq,
      ← Matrix.mul_assoc, hre]
  have hr : W * M * Wᴴ = U * Uᴴ := by
    rw [hm, ← gram_mul, ← Matrix.mul_assoc]
    have he : W * L * U = U := by
      unfold W L
      rw [ten_mul]
      exact ten_fix U _ hre
    rw [he]
  have hmne : M ≠ 0 := fun h => hne (by rw [← hr, h, Matrix.mul_zero, Matrix.zero_mul])
  have hmp : M.PosSemidef := hm.symm ▸ posSemidef_self_mul_conjTranspose _
  obtain ⟨hp, hu, hmin⟩ := lam_spec hmp hmne
  refine ⟨hp, ?_, ?_⟩
  · have H := sandwich_le hu W
    rwa [hr, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hw] at H
  · intro t ht h
    apply hmin
    have H := sandwich_le h L
    rw [hl, Matrix.mul_smul, Matrix.smul_mul] at H
    apply H.trans
    have hP : L * idTensor (a := a) B * L ≤ 1 := by
      unfold L
      rw [ten_mul, ten_mul]
      exact ten_le_one hle
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp hP).smul ht

-- A linear operation confined to the conditioning register can only raise
-- the self-conditional entropy, including when the output vanishes.
private lemma entropy_filter (U : Matrix (a × b) d ℂ) (T : Matrix b b ℂ) :
    let V := idTensor (a := a) T * U
    condEntSelf (U * Uᴴ) ≤ condEntSelf (V * Vᴴ) := by
  intro V
  unfold condEntSelf condEnt
  by_cases hv : V * Vᴴ = 0
  · rw [if_pos hv]
    exact le_top
  have hu : U * Uᴴ ≠ 0 := fun he => hv (by
    unfold V
    rw [gram_mul, he, Matrix.mul_zero, Matrix.zero_mul])
  rw [if_neg hu, if_neg hv, negLog2, negLog2]
  obtain ⟨pu, bound, _⟩ := cond_spec U hu
  obtain ⟨pv, _, least⟩ := cond_spec V hv
  apply EReal.coe_le_coe_iff.mpr
  apply neg_le_neg
  apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) pv pu).mpr
  apply least _ pu.le
  unfold V
  rw [marg_mul, gram_mul, ten_adj]
  have H := sandwich_le bound (idTensor (a := a) T)
  rwa [Matrix.mul_smul, Matrix.smul_mul, ten_adj, ten_mul, ten_mul] at H

end Operators

section Splits

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

-- Since the spectral interval does not contain zero, the projector
-- factors through the operator itself.
private lemma proj_factor {M : Matrix a a ℂ} (hm : M.IsHermitian)
    {I : Set ℝ} (hi : 0 ∉ I) : ∃ F : Matrix a a ℂ, specProj M I = M * F := by
  let f := I.indicator (fun _ => (1 : ℝ))
  let g := fun x : ℝ => f x / x
  have hf : (spectrum ℝ M).Finite := by
    rw [hm.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  refine ⟨cfc g M, ?_⟩
  calc
    specProj M I = cfc (fun x : ℝ => x * g x) M := by
      unfold specProj
      apply cfc_congr
      intro x _
      by_cases hx : x = 0
      · simp [hx, hi]
      · exact (mul_div_cancel₀ (f x) hx).symm
    _ = _ := by
      rw [cfc_mul (fun x : ℝ => x) g M (hf.continuousOn _) (hf.continuousOn _),
        cfc_id' ℝ M hm.isSelfAdjoint]

private def asAD (φ : (a × (b × c)) × d → ℂ) : Matrix (a × d) (b × c) ℂ :=
  Matrix.of fun p q => φ ((p.1,q),p.2)

private lemma cond_asAD (φ : (a × (b × c)) × d → ℂ) (σ : Matrix c c ℂ) :
    asAD (condVec φ σ) = asAD φ * (idTensor (a := b) (invSqrt σ))ᵀ := by
  ext ⟨x,w⟩ ⟨y,z⟩
  simp [asAD, condVec, opC, mulVec, dotProduct, Matrix.mul_apply, idTensor,
    Fintype.sum_prod_type, Matrix.one_apply, ite_and, ite_mul, mul_ite, mul_comm]

private lemma split_asAD (φ : (a × (b × c)) × d → ℂ) (σ : Matrix c c ℂ)
    (m : ℕ) (h : ℕ → ℝ) (i : Fin m) :
    asAD (splitVec φ σ m h i) = splitQ φ σ m h i * asAD φ := by
  ext ⟨x,w⟩ ⟨y,z⟩
  simp [asAD, splitVec, opAD, mulVec, dotProduct, Matrix.mul_apply,
    Fintype.sum_prod_type, ite_mul]

-- Write the action of Q on AD equivalently as a linear filter on BC.
private lemma split_filter (φ : (a × (b × c)) × d → ℂ) (σ : Matrix c c ℂ)
    (m : ℕ) (h : ℕ → ℝ) (i : Fin m) :
    ∃ T : Matrix (b × c) (b × c) ℂ, ∀ p : (a × (b × c)) × d,
      splitVec φ σ m h i p = ∑ u, T p.1.2 u * φ ((p.1.1,u),p.2) := by
  let V := asAD (condVec φ σ)
  have hV : condOpAD φ σ = V * Vᴴ := by
    ext p q
    simp [condOpAD, V, asAD, Matrix.mul_apply, Fintype.sum_prod_type]
  have hm : (condOpAD φ σ).IsHermitian := by
    rw [hV]
    exact (posSemidef_self_mul_conjTranspose _).isHermitian
  obtain ⟨F, hf⟩ := proj_factor hm
    (I := splitInterval m h i ∩ Set.Ioi 0) (by simp)
  let L := (idTensor (a := b) (invSqrt σ))ᵀ
  let K := L * (Vᴴ * (F * asAD φ))
  have he : asAD (splitVec φ σ m h i) = asAD φ * K := by
    rw [split_asAD, splitQ, hf, hV]
    have hL : V = asAD φ * L := cond_asAD φ σ
    unfold K
    rw [hL]
    simp only [Matrix.mul_assoc]
  refine ⟨Kᵀ, ?_⟩
  rintro ⟨⟨x,y⟩,w⟩
  have H := congrArg (fun M => M (x,w) y) he
  simpa [asAD, Matrix.mul_apply, mul_comm] using H

end Splits

section Levels

variable {X E R : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
  [Fintype R] [DecidableEq R] {n : ℕ}

private lemma level_filter (φ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ)
    (m : ℕ) (k : Fin n) (i : Fin m) :
    let e := levelEquiv X E R n k
    ∃ T : Matrix (BlkB X n k × E) (BlkB X n k × E) ℂ, ∀ p,
      (levelQ σ m k i φ *ᵥ φ) p =
        ∑ u, T (e p).1.2 u * φ (e.symm (((e p).1.1,u),(e p).2)) := by
  intro e
  let ψ := φ ∘ e.symm
  let h := cor55h ψ σ m
  obtain ⟨T,hT⟩ := split_filter ψ σ m h i
  refine ⟨T, fun p => ?_⟩
  change _ = ∑ u, T (e p).1.2 u * ψ (((e p).1.1,u),(e p).2)
  rw [← hT]
  unfold splitVec
  rw [mulVec, dotProduct, mulVec, dotProduct]
  rw [← Equiv.sum_comp e]
  simp only [levelQ, Matrix.submatrix_apply, ψ, Function.comp_apply, Equiv.symm_apply_apply]
  rfl

-- Use the exact partition of the coordinates in the entropy marginal:
-- first the singleton {j}, then the suffix with E, then the past with R.
private abbrev SingleX (X : Type) (j : Fin n) := {i // i ∈ ({j} : Finset (Fin n))} → X
private abbrev Future (X E : Type) (j : Fin n) :=
  ({i // i ∈ above n (j.val + 1)} → X) × E
private abbrev Past (X R : Type) (j : Fin n) :=
  ({i // i ∉ ({j} : Finset (Fin n)) ∧ i ∉ above n (j.val + 1)} → X) × R

private def pointAt (j : Fin n) (x : SingleX X j) (y : Future X E j) (z : Past X R j) :
    ((Fin n → X) × E) × R :=
  ((glue2 {j} (above n (j.val + 1)) x y.1 z.1, y.2), z.2)

private def amp (j : Fin n) (φ : ((Fin n → X) × E) × R → ℂ) :
    Matrix (SingleX X j × Future X E j) (Past X R j) ℂ :=
  Matrix.of fun p z => φ (pointAt j p.1 p.2 z)

private lemma mem_above {i j : Fin n} (h : j < i) : i ∈ above n (j.val + 1) :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

private def restrictLater {j k : Fin n} (h : j < k) (y : Future X E j) :
    BlkB X n k × E :=
  (fun i => y.1 ⟨i.val.val, mem_above (h.trans i.property)⟩, y.2)

private def replaceLater {j k : Fin n} (y : Future X E j) (u : BlkB X n k × E) :
    Future X E j :=
  (fun i => if hi : k < i.val then u.1 ⟨⟨i.val, hi.ne'⟩,hi⟩ else y.1 i, u.2)

omit [Fintype X] [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R] in
private lemma read_later {j k : Fin n} (h : j < k) (x : SingleX X j)
    (y : Future X E j) (z : Past X R j) :
    (levelEquiv X E R n k (pointAt j x y z)).1.2 = restrictLater h y := by
  refine Prod.ext (funext fun i => ?_) rfl
  change glue2 {j} (above n (j.val + 1)) x y.1 z.1 i.val.val = _
  have hi := h.trans i.property
  simp [glue2, hi.ne', mem_above hi, restrictLater]

omit [Fintype X] [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R] in
private lemma replace_later {j k : Fin n} (h : j < k) (x : SingleX X j)
    (y : Future X E j) (z : Past X R j) (u : BlkB X n k × E) :
    let e := levelEquiv X E R n k
    let p := pointAt j x y z
    e.symm (((e p).1.1,u),(e p).2) = pointAt j x (replaceLater y u) z := by
  intro e p
  apply e.injective
  rw [Equiv.apply_symm_apply]
  have same (i : Fin n) (hi : ¬ k < i) :
      p.1.1 i = (pointAt j x (replaceLater y u) z).1.1 i := by
    simp [p, pointAt, glue2, replaceLater, hi]
  refine Prod.ext (Prod.ext (same k (lt_irrefl _)) ?_) (Prod.ext ?_ rfl)
  · rw [read_later h]
    refine Prod.ext (funext fun i => ?_) rfl
    simp [restrictLater, replaceLater, i.property]
  · exact funext fun i => same i.val.val i.property

private def Filtered (j : Fin n) (φ ψ : ((Fin n → X) × E) × R → ℂ) : Prop :=
  ∃ T : Matrix (Future X E j) (Future X E j) ℂ,
    amp j ψ = idTensor (a := SingleX X j) T * amp j φ

-- Extend the BC filter at a later split k by the identity on (j,k].
private lemma step_filtered (φ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ)
    (m : ℕ) {j k : Fin n} (h : j < k) (i : Fin m) :
    Filtered j φ (levelQ σ m k i φ *ᵥ φ) := by
  obtain ⟨T, hT⟩ := level_filter φ σ m k i
  let L : Matrix (Future X E j) (Future X E j) ℂ := Matrix.of fun y y' =>
    ∑ u, if replaceLater y u = y' then T (restrictLater h y) u else 0
  refine ⟨L, ?_⟩
  ext ⟨x,y⟩ z
  rw [ten_apply]
  change (levelQ σ m k i φ *ᵥ φ) (pointAt j x y z) = _
  rw [hT, read_later h]
  simp only [L, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Future X E j)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [replace_later h]
  simp [ite_mul, amp]

omit [DecidableEq X] [Fintype E] [DecidableEq E] [DecidableEq R] in
private lemma amp_gram (j : Fin n) (φ : ((Fin n → X) × E) × R → ℂ) :
    margXXE {j} (above n (j.val + 1)) (stateXE φ) = amp j φ * (amp j φ)ᴴ := by
  ext p q
  simp only [margXXE, stateXE, ptraceRight, SampMinEnt.proj, vecMulVec_apply,
    Pi.star_apply, Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply,
    Fintype.sum_prod_type, amp, pointAt]

omit [Fintype R] [DecidableEq R] [DecidableEq E] in
private lemma filtered_trans {j : Fin n} {φ ψ χ : ((Fin n → X) × E) × R → ℂ}
    (h : Filtered j φ ψ) (h' : Filtered j ψ χ) : Filtered j φ χ := by
  obtain ⟨T, ht⟩ := h
  obtain ⟨L, hl⟩ := h'
  exact ⟨L * T, by rw [hl, ht, ← Matrix.mul_assoc, ten_mul]⟩

omit [Fintype R] [DecidableEq R] [DecidableEq E] in
private lemma filtered_sum {ι : Type} (s : Finset ι) {j : Fin n}
    {φ : ((Fin n → X) × E) × R → ℂ} (f : ι → ((Fin n → X) × E) × R → ℂ)
    (h : ∀ i ∈ s, Filtered j φ (f i)) : Filtered j φ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    ext ⟨x,y⟩ z
    rw [ten_apply]
    simp [amp]
  | @insert i s hi ih =>
    obtain ⟨T, ht⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨L, hl⟩ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    refine ⟨T + L, ?_⟩
    rw [Finset.sum_insert hi]
    have ha (ψ χ : ((Fin n → X) × E) × R → ℂ) :
        amp j (ψ + χ) = amp j ψ + amp j χ := rfl
    rw [ha, ht, hl]
    ext ⟨x,y⟩ z
    simp only [Matrix.add_apply, ten_apply, add_mul, Finset.sum_add_distrib]

private lemma descendant (Ψ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ) (m : ℕ)
    (γ : Fin n → Fin m) (j : Fin n) :
    Filtered j (splitState Ψ σ m (j.val + 1) (pre γ (j.val + 1) j.isLt))
      (splitState Ψ σ m n γ) := by
  suffices h : ∀ l (hl : l ≤ n), j.val + 1 ≤ l →
      Filtered j (splitState Ψ σ m (j.val + 1) (pre γ (j.val + 1) j.isLt))
        (splitState Ψ σ m l (pre γ l hl)) from h n le_rfl j.isLt
  intro l hl hj
  induction l, hj using Nat.le_induction with
  | base =>
    refine ⟨1, ?_⟩
    rw [idTensor, one_kronecker_one, Matrix.one_mul]
  | succ k hk ih =>
    conv => rhs; rw [splitState, dif_pos (show k < n from hl)]
    exact filtered_trans (ih (by omega))
      (step_filtered _ σ m (k := ⟨k, hl⟩) (j := j) hk _)

private lemma recombine_entropy (Ψ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ)
    (m : ℕ) (Γ : Finset (Fin n → Fin m)) (j : Fin n) (β : Fin (j.val + 1) → Fin m) :
    entCoord j (above n (j.val + 1)) (stateXE (splitState Ψ σ m (j.val + 1) β)) ≤
      entCoord j (above n (j.val + 1))
        (stateXE (recState Ψ σ m Γ (j.val + 1) j.isLt β)) := by
  have h : Filtered j (splitState Ψ σ m (j.val + 1) β)
      (recState Ψ σ m Γ (j.val + 1) j.isLt β) := by
    unfold recState
    apply filtered_sum
    intro γ hγ
    rw [← (Finset.mem_filter.mp hγ).2]
    exact descendant Ψ σ m γ j
  obtain ⟨T, ht⟩ := h
  unfold entCoord
  rw [amp_gram, amp_gram, ht]
  exact entropy_filter _ T

private lemma rec_leaf (Ψ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ)
    (m : ℕ) (Γ : Finset (Fin n → Fin m)) (α : Fin n → Fin m) :
    recState Ψ σ m Γ n le_rfl α = if α ∈ Γ then splitState Ψ σ m n α else 0 := by
  have he (γ : Fin n → Fin m) : pre γ n le_rfl = γ := rfl
  simp [recState, he, Finset.sum_filter]

omit [DecidableEq X] [DecidableEq R] in
private lemma empty_zero (σ : Matrix E E ℂ) :
    entEmptyE (stateXE (0 : ((Fin n → X) × E) × R → ℂ)) σ = ⊤ := by
  have hm : margE (stateXE (0 : ((Fin n → X) × E) × R → ℂ)) = 0 := by
    ext i k
    simp [margE, ptraceLeft, stateXE, ptraceRight, SampMinEnt.proj]
  rw [entEmptyE, hm, emptyEnt, if_pos rfl]

omit [DecidableEq R] in
private lemma sum_coord_ne_bot (S : Finset (Fin n))
    (φ : Fin n → ((Fin n → X) × E) × R → ℂ) :
    (∑ j ∈ S, entCoord j (above n (j.val + 1)) (stateXE (φ j))) ≠ ⊥ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, EReal.add_ne_bot_iff]
    refine ⟨?_, ih⟩
    unfold entCoord condEntSelf condEnt negLog2
    split <;> simp

end Levels

theorem solution {X E R : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] {n : ℕ} (Ψ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ)
    (m : ℕ) (hset : Section6Setting Ψ σ m) (lam : ℝ) (S : Finset (Fin n)) :
    (((lam * S.card * Real.logb 2 (Fintype.card X)) : ℝ) : EReal) ≤
      ⨅ α : Fin n → Fin m, recPathWeight Ψ σ m (goodPaths Ψ σ m lam S) S α := by
  -- The filter argument works for arbitrary initial vectors and split thresholds.
  apply le_iInf
  intro α
  let Γ := goodPaths Ψ σ m lam S
  by_cases h : α ∈ Γ
  · have hg := (Finset.mem_filter.mp h).2
    apply le_trans hg
    unfold pathWeight recPathWeight
    rw [rec_leaf, if_pos h]
    apply add_le_add le_rfl
    exact Finset.sum_le_sum fun j _ => recombine_entropy Ψ σ m Γ j _
  · unfold recPathWeight
    rw [rec_leaf, if_neg h, empty_zero, EReal.top_add_of_ne_bot]
    · exact le_top
    · exact sum_coord_ne_bot S (fun j =>
        recState Ψ σ m Γ (j.val + 1) j.isLt (pre α (j.val + 1) j.isLt))
