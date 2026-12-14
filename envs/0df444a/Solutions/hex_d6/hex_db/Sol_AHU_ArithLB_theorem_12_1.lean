-- Prove2me | solution 1 for AHU.ArithLB.theorem_12_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T00:23:23.795856+00:00
-- url     : https://prove2.me/submissions/8c225923-5b2a-44a8-91b2-31d57c1cb7b7

import Mathlib
import Definitions.hex_4a.hex_49.Def_AHU_ArithLB_Computation
import Definitions.hex_3d.hex_98.Def_AHU_ArithLB_LinIndepModConst
import Definitions.hex_a3.hex_42.Def_AHU_ArithLB_MatVec

open MvPolynomial AHU.ArithLB

private noncomputable def stripConst {τ F : Type*} [CommRing F] :
    MvPolynomial τ F →ₗ[F] MvPolynomial τ F where
  toFun f := f - C (constantCoeff f)
  map_add' f g := by simp [map_add]; ring
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_C_mul, map_mul, constantCoeff_C, mul_sub]

private lemma stripConst_C {τ F : Type*} [CommRing F] (c : F) :
    stripConst (C c : MvPolynomial τ F) = 0 := by
  simp [stripConst]

private lemma isConstVec_iff_strip {τ F : Type*} [CommRing F] {m : ℕ}
    (w : Fin m → MvPolynomial τ F) :
    IsConstVec w ↔ ∀ j, stripConst (w j) = 0 := by
  constructor
  · intro hw j
    rcases hw j with ⟨c, hc⟩
    simp [hc, stripConst]
  · intro hw j
    refine ⟨constantCoeff (w j), ?_⟩
    exact sub_eq_zero.mp (hw j)

private noncomputable def xCoeff {F : Type*} [CommRing F] {n p : ℕ} (j : Fin p) :
    MvPolynomial (Fin n ⊕ Fin p) F →ₗ[F] MvPolynomial (Fin n) F :=
  (MvPolynomial.aeval (Sum.elim (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F)
    (fun _ : Fin p => (0 : MvPolynomial (Fin n) F)))).toLinearMap.comp
    (MvPolynomial.pderiv (Sum.inr j)).toLinearMap

private lemma pderiv_rename_inl {F : Type*} [CommRing F] {n p : ℕ} (j : Fin p)
    (g : MvPolynomial (Fin n) F) :
    MvPolynomial.pderiv (Sum.inr j) (rename (Sum.inl : Fin n → Fin n ⊕ Fin p) g) = 0 := by
  induction g using MvPolynomial.induction_on with
  | C c => simp
  | add f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X f i ih =>
    simp only [map_mul, rename_X, Derivation.leibniz, ih, smul_eq_mul, mul_zero, add_zero]
    rw [MvPolynomial.pderiv_X]
    simp

private lemma aeval_elim_rename_inl {F : Type*} [CommRing F] {n p : ℕ}
    (g : MvPolynomial (Fin n) F) :
    MvPolynomial.aeval (Sum.elim (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F)
      (fun _ : Fin p => (0 : MvPolynomial (Fin n) F)))
      (rename (Sum.inl : Fin n → Fin n ⊕ Fin p) g) = g := by
  rw [MvPolynomial.aeval_rename]
  have hcomp : Sum.elim (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F)
      (fun _ : Fin p => (0 : MvPolynomial (Fin n) F)) ∘ Sum.inl = MvPolynomial.X := by
    funext i; rfl
  rw [hcomp, MvPolynomial.aeval_X_left]
  rfl

private lemma xCoeff_C {F : Type*} [CommRing F] {n p : ℕ} (j : Fin p) (c : F) :
    xCoeff (n := n) j (C c : MvPolynomial (Fin n ⊕ Fin p) F) = 0 := by
  simp [xCoeff]

private lemma xCoeff_X_inl {F : Type*} [CommRing F] {n p : ℕ} (j : Fin p) (i : Fin n) :
    xCoeff (n := n) j (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin p) F) = 0 := by
  simp [xCoeff, MvPolynomial.pderiv_X]

private lemma xCoeff_X_inr {F : Type*} [CommRing F] {n p : ℕ} (j j' : Fin p) :
    xCoeff (n := n) j (X (Sum.inr j') : MvPolynomial (Fin n ⊕ Fin p) F) =
      if j' = j then C (1 : F) else C (0 : F) := by
  simp only [xCoeff, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Derivation.coeFn_coe,
    MvPolynomial.pderiv_X]
  by_cases h : j' = j
  · subst h; simp
  · have h' : (Sum.inr j' : Fin n ⊕ Fin p) ≠ Sum.inr j := by simpa using h
    simp [h, h']

private lemma xCoeff_matVec {F : Type*} [CommRing F] {n r p : ℕ}
    (M : Matrix (Fin r) (Fin p) (MvPolynomial (Fin n) F)) (i : Fin r) (j : Fin p) :
    xCoeff j (matVec M i) = M i j := by
  unfold matVec
  rw [map_sum]
  have hterm : ∀ j' : Fin p,
      xCoeff j (rename Sum.inl (M i j') * X (Sum.inr j')) = if j' = j then M i j else 0 := by
    intro j'
    change MvPolynomial.aeval (Sum.elim (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F)
        (fun _ : Fin p => (0 : MvPolynomial (Fin n) F)))
        (MvPolynomial.pderiv (Sum.inr j) (rename Sum.inl (M i j') * X (Sum.inr j'))) = _
    rw [Derivation.leibniz, pderiv_rename_inl, smul_zero, add_zero, smul_eq_mul,
      MvPolynomial.pderiv_X, map_mul]
    by_cases h : j' = j
    · subst h
      rw [Pi.single_eq_same, map_one, mul_one]
      simp only [↓reduceIte]
      exact aeval_elim_rename_inl (M i j')
    · have h' : (Sum.inr j' : Fin n ⊕ Fin p) ≠ Sum.inr j := by simpa using h
      simp [h, h']
  simp [hterm]

private noncomputable def psiMap {F : Type*} [CommRing F] {n p : ℕ} :
    MvPolynomial (Fin n ⊕ Fin p) F →ₗ[F] (Fin p → MvPolynomial (Fin n) F) :=
  LinearMap.pi (fun j => stripConst.comp (xCoeff j))

private lemma psiMap_C {F : Type*} [CommRing F] {n p : ℕ} (c : F) :
    psiMap (n := n) (p := p) (C c : MvPolynomial (Fin n ⊕ Fin p) F) = 0 := by
  ext j; simp [psiMap, xCoeff_C]

private lemma psiMap_X_inl {F : Type*} [CommRing F] {n p : ℕ} (i : Fin n) :
    psiMap (n := n) (p := p) (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin p) F) = 0 := by
  ext j; simp [psiMap, xCoeff_X_inl]

private lemma psiMap_X_inr {F : Type*} [CommRing F] {n p : ℕ} (j' : Fin p) :
    psiMap (n := n) (p := p) (X (Sum.inr j') : MvPolynomial (Fin n ⊕ Fin p) F) = 0 := by
  ext j
  simp only [psiMap, LinearMap.pi_apply, LinearMap.comp_apply, xCoeff_X_inr, Pi.zero_apply]
  split_ifs <;> simp [stripConst]

private lemma psiMap_matVec {F : Type*} [CommRing F] {n r p : ℕ}
    (M : Matrix (Fin r) (Fin p) (MvPolynomial (Fin n) F)) (i : Fin r) :
    psiMap (matVec M i) = fun j => stripConst (M i j) := by
  ext j
  simp [psiMap, xCoeff_matVec]

private lemma prefixValues_eq_of_le {σ F : Type*} [CommRing F] (P : Computation σ F) :
    ∀ {k₁ k₂ : ℕ} (h₁ : k₁ ≤ P.length) (h₂ : k₂ ≤ P.length) (hle : k₁ ≤ k₂) (t : Fin k₁),
      P.prefixValues k₁ h₁ t = P.prefixValues k₂ h₂ ⟨t.val, Nat.lt_of_lt_of_le t.isLt hle⟩ := by
  intro k₁ k₂ h₁ h₂ hle
  induction k₂ with
  | zero =>
    intro t
    have : k₁ = 0 := Nat.eq_zero_of_le_zero hle
    subst this
    exact Fin.elim0 t
  | succ k₂ ih =>
    intro t
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hle' : k₁ ≤ k₂ := Nat.le_of_lt_succ hlt
      have hcast : (⟨t.val, Nat.lt_of_lt_of_le t.isLt hle⟩ : Fin (k₂ + 1)) =
          Fin.castSucc ⟨t.val, Nat.lt_of_lt_of_le t.isLt hle'⟩ := rfl
      rw [hcast, Computation.prefixValues, Fin.snoc_castSucc]
      exact ih (Nat.le_of_succ_le h₂) hle' t

private lemma prefixValues_last {σ F : Type*} [CommRing F] (P : Computation σ F)
    (k : ℕ) (hk : k < P.length) :
    P.value ⟨k, hk⟩ = (P.step ⟨k, hk⟩).value (P.prefixValues k hk.le) := by
  have h1 := prefixValues_eq_of_le P (Nat.succ_le_of_lt hk) le_rfl (Nat.succ_le_of_lt hk)
    (Fin.last k)
  calc P.value ⟨k, hk⟩
      = P.prefixValues (k + 1) (Nat.succ_le_of_lt hk) (Fin.last k) := h1.symm
    _ = (P.step ⟨k, hk⟩).value (P.prefixValues k hk.le) := by simp [Computation.prefixValues]

theorem solution {F : Type*} [Field F] {n p m r : ℕ}
    (M : Matrix (Fin m) (Fin p) (MvPolynomial (Fin n) F))
    (hr : rowRankModConst M = r)
    (P : Computation (Fin n ⊕ Fin p) F) (hP : P.Computes (matVec M)) :
    r ≤ P.mulCount := by
  classical
  -- Step 1: Extract a set S of r rows linearly independent modulo F^p.
  let A : Set ℕ := {k | ∃ s : Finset (Fin m), s.card = k ∧ LinIndepModConst (fun i : s => M i)}
  have hA_ne : A.Nonempty := ⟨0, ∅, rfl, fun u _ i => (Finset.notMem_empty i.1 i.2).elim⟩
  have hA_bdd : BddAbove A := by
    refine ⟨m, ?_⟩
    rintro k ⟨s, rfl, _⟩
    simpa using s.card_le_univ
  have hr_mem : r ∈ A := by
    rw [← hr]
    exact Nat.sSup_mem hA_ne hA_bdd
  rcases hr_mem with ⟨S, hScard, hSind⟩

  -- Step 2: Span of psiMap applied to multiplication step outputs.
  let K : Finset (Fin P.length) := Finset.univ.filter (fun k : Fin P.length => (P.step k).op = Op.mul)
  let W : Submodule F (Fin p → MvPolynomial (Fin n) F) :=
    Submodule.span F (Set.range (fun k : K => psiMap (P.value k.1)))

  -- Step 3: Every computation value maps into W under psiMap.
  have hprefix : ∀ (k : ℕ) (hk : k ≤ P.length) (t : Fin k),
      psiMap (P.prefixValues k hk t) ∈ W := by
    intro k
    induction k with
    | zero => intro _ t; exact Fin.elim0 t
    | succ k ih =>
      intro hk t
      have hoperand : ∀ (opnd : Operand (Fin n ⊕ Fin p) F k),
          psiMap (opnd.value (P.prefixValues k (Nat.le_of_succ_le hk))) ∈ W := by
        intro opnd
        cases opnd with
        | input x =>
          cases x with
          | inl i => simp [Operand.value, psiMap_X_inl]
          | inr j => simp [Operand.value, psiMap_X_inr]
        | const c => simp [Operand.value, psiMap_C]
        | var j => exact ih (Nat.le_of_succ_le hk) j
      refine Fin.lastCases ?_ ?_ t
      · simp only [Computation.prefixValues, Fin.snoc_last]
        have hstep_val : (P.step ⟨k, hk⟩).value (P.prefixValues k (Nat.le_of_succ_le hk)) =
            P.value ⟨k, hk⟩ := (prefixValues_last P k hk).symm
        cases hop : (P.step ⟨k, hk⟩).op
        · simp only [Step.value, hop, Op.apply, map_add]
          exact W.add_mem (hoperand _) (hoperand _)
        · simp only [Step.value, hop, Op.apply, map_sub]
          exact W.sub_mem (hoperand _) (hoperand _)
        · rw [hstep_val]
          have hkK : (⟨k, hk⟩ : Fin P.length) ∈ K := by
            simp [K, hop]
          exact Submodule.subset_span ⟨⟨⟨k, hk⟩, hkK⟩, rfl⟩
      · intro j
        simp only [Computation.prefixValues, Fin.snoc_castSucc]
        exact ih (Nat.le_of_succ_le hk) j

  have hval_mem : ∀ k : Fin P.length, psiMap (P.value k) ∈ W := fun k => hprefix P.length le_rfl k

  -- Step 4: Rows of M in S map into W and are linearly independent over F.
  have hrow_mem : ∀ i : S, (fun j => stripConst (M i.1 j)) ∈ W := by
    intro i
    rcases hP i.1 with ⟨k, hk⟩
    rw [← psiMap_matVec M i.1, ← hk]
    exact hval_mem k

  let rowVec : S → W := fun i => ⟨fun j => stripConst (M i.1 j), hrow_mem i⟩
  have hrow_ind : LinearIndependent F rowVec := by
    rw [Fintype.linearIndependent_iff]
    intro u hu
    have hconst : IsConstVec (fun j => ∑ i : S, C (u i) * M i.1 j) := by
      rw [isConstVec_iff_strip]
      intro j
      have h0 : (∑ i : S, u i • rowVec i).1 j = 0 := by rw [hu]; rfl
      have h1 : stripConst (∑ i : S, C (u i) * M i.1 j) = (∑ i : S, u i • rowVec i).1 j := by
        rw [map_sum]
        simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, SetLike.val_smul,
          Pi.smul_apply, rowVec, smul_eq_C_mul]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]
      rw [h1, h0]
    exact hSind u hconst

  -- Step 5: Compare cardinality of S with finrank of W ≤ K.card = P.mulCount.
  have : FiniteDimensional F W :=
    FiniteDimensional.span_of_finite F (Set.finite_range _)
  have hle1 : Fintype.card S ≤ Module.finrank F W := hrow_ind.fintype_card_le_finrank
  have hle2 : Module.finrank F W ≤ K.card := by
    calc Module.finrank F W
        ≤ (Finset.image (fun k : K => psiMap (P.value k.1)) Finset.univ).card := by
          simpa [W, Finset.coe_image, Finset.coe_univ, Set.image_univ] using
            finrank_span_le_card (R := F) (Set.range (fun k : K => psiMap (P.value k.1)))
      _ ≤ (Finset.univ : Finset K).card := Finset.card_image_le
      _ = K.card := by simp
  have hcardS : Fintype.card S = r := by simpa using hScard
  have hcardK : K.card = P.mulCount := rfl
  omega
