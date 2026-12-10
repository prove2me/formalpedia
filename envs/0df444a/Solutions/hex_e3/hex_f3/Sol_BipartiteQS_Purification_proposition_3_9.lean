-- Prove2me | solution 1 for BipartiteQS.Purification.proposition_3_9
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T23:28:45.720171+00:00
-- url     : https://prove2.me/submissions/c97da04d-403a-4151-a37a-e3ff187adc66

import Mathlib
import Definitions.hex_9d.hex_1e.Def_BipartiteQS_Purification_LOCC


open Matrix
open scoped Kronecker ComplexOrder

namespace BipartiteQS.Purification

/-- The perspective `φ(X) = tr(X) · E(X / tr X)` of a correlation measure. -/
noncomputable def v39phi
    (E : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B],
      Matrix (A × B) (A × B) ℂ → ℝ)
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (X : Matrix (A × B) (A × B) ℂ) : ℝ :=
  X.trace.re * E ((((X.trace.re)⁻¹ : ℝ) : ℂ) • X)

theorem v39_avg_eq
    (E : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B],
      Matrix (A × B) (A × B) ℂ → ℝ)
    {A B A' B' J : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] [Fintype J]
    (Λ : J → Matrix (A × B) (A × B) ℂ → Matrix (A' × B') (A' × B') ℂ)
    (X : Matrix (A × B) (A × B) ℂ) : ensembleAvg E Λ X = ∑ j, v39phi E (Λ j X) := by
  unfold ensembleAvg v39phi; push_cast; rfl

theorem v39_tr {n : Type} [Fintype n] {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    ((X.trace.re : ℝ) : ℂ) = X.trace ∧ 0 ≤ X.trace.re := by
  have h := hX.trace_nonneg
  exact ⟨(Complex.eq_re_of_ofReal_le h).symm, (Complex.nonneg_iff.mp h).1⟩

theorem v39_zero_of_tr {n : Type} [Fintype n] {X : Matrix n n ℂ} (hX : X.PosSemidef)
    (h : X.trace.re = 0) : X = 0 := by
  rw [← hX.trace_eq_zero_iff, ← (v39_tr hX).1, h]; simp

theorem v39_phi_zero
    (E : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B],
      Matrix (A × B) (A × B) ℂ → ℝ)
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] :
    v39phi E (0 : Matrix (A × B) (A × B) ℂ) = 0 := by
  simp [v39phi]

theorem v39_phi_smul
    (E : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B],
      Matrix (A × B) (A × B) ℂ → ℝ)
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (t : ℝ) (ht : t ≠ 0) (X : Matrix (A × B) (A × B) ℂ) :
    v39phi E (((t : ℝ) : ℂ) • X) = t * v39phi E X := by
  unfold v39phi
  have htr : ((((t : ℝ) : ℂ) • X).trace).re = t * X.trace.re := by
    rw [trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [htr, smul_smul]
  have hs : (((t * X.trace.re)⁻¹ : ℝ) : ℂ) * ((t : ℝ) : ℂ) = (((X.trace.re)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, mul_inv, mul_comm t⁻¹, mul_assoc, inv_mul_cancel₀ ht, mul_one]
  rw [hs]; ring

theorem v39_phi_density
    (E : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B],
      Matrix (A × B) (A × B) ℂ → ℝ)
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : WildeQIT.IsDensityOperator ρ) : v39phi E ρ = E ρ := by
  unfold v39phi
  rw [hρ.2]; simp

/-- Conv makes the perspective subadditive on positive semidefinite operators. -/
theorem v39_phi_add
    (E : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B],
      Matrix (A × B) (A × B) ℂ → ℝ) (hconv : Conv E)
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {X Y : Matrix (A × B) (A × B) ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    v39phi E (X + Y) ≤ v39phi E X + v39phi E Y := by
  obtain ⟨eX, ha⟩ := v39_tr hX
  obtain ⟨eY, hb⟩ := v39_tr hY
  set a := X.trace.re with hadef
  set b := Y.trace.re with hbdef
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · rw [v39_zero_of_tr hX ha0.symm, zero_add, v39_phi_zero, zero_add]
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · rw [v39_zero_of_tr hY hb0.symm, add_zero, v39_phi_zero, add_zero]
  have hρ : WildeQIT.IsDensityOperator (((a⁻¹ : ℝ) : ℂ) • X) := by
    refine ⟨hX.smul (by exact_mod_cast (inv_pos.mpr ha0).le), ?_⟩
    rw [trace_smul, smul_eq_mul, ← eX, ← Complex.ofReal_mul, inv_mul_cancel₀ ha0.ne']; simp
  have hσ : WildeQIT.IsDensityOperator (((b⁻¹ : ℝ) : ℂ) • Y) := by
    refine ⟨hY.smul (by exact_mod_cast (inv_pos.mpr hb0).le), ?_⟩
    rw [trace_smul, smul_eq_mul, ← eY, ← Complex.ofReal_mul, inv_mul_cancel₀ hb0.ne']; simp
  set p := a / (a + b) with hp
  have hab : 0 < a + b := by linarith
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hab]; linarith
  have hc := hconv A B (((a⁻¹ : ℝ) : ℂ) • X) (((b⁻¹ : ℝ) : ℂ) • Y) p hρ hσ hp0 hp1
  have htr : (X + Y).trace.re = a + b := by rw [trace_add, Complex.add_re]
  have hmat : ((((a + b))⁻¹ : ℝ) : ℂ) • (X + Y) =
      ((p : ℝ) : ℂ) • (((a⁻¹ : ℝ) : ℂ) • X) + ((1 - p : ℝ) : ℂ) • (((b⁻¹ : ℝ) : ℂ) • Y) := by
    rw [smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 3
    · rw [hp]; field_simp
    · rw [hp]; field_simp; ring
  unfold v39phi
  rw [htr, hmat]
  have e1 : p * (a + b) = a := by rw [hp]; field_simp
  have e2 : (1 - p) * (a + b) = b := by rw [hp]; field_simp; ring
  calc (a + b) * E (((p : ℝ) : ℂ) • (((a⁻¹ : ℝ) : ℂ) • X) + ((1 - p : ℝ) : ℂ) • (((b⁻¹ : ℝ) : ℂ) • Y))
      ≤ (a + b) * (p * E (((a⁻¹ : ℝ) : ℂ) • X) + (1 - p) * E (((b⁻¹ : ℝ) : ℂ) • Y)) :=
        mul_le_mul_of_nonneg_left hc hab.le
    _ = a * E (((a⁻¹ : ℝ) : ℂ) • X) + b * E (((b⁻¹ : ℝ) : ℂ) • Y) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, mul_comm (a + b) p, e1, mul_comm (a + b) (1 - p), e2]

theorem v39_phi_sum
    (E : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B],
      Matrix (A × B) (A × B) ℂ → ℝ) (hconv : Conv E)
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {ι : Type}
    (s : Finset ι) (Y : ι → Matrix (A × B) (A × B) ℂ) (hY : ∀ i ∈ s, (Y i).PosSemidef) :
    v39phi E (∑ i ∈ s, Y i) ≤ ∑ i ∈ s, v39phi E (Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v39_phi_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hYa := hY a (Finset.mem_insert_self a s)
    have hYs : ∀ i ∈ s, (Y i).PosSemidef := fun i hi => hY i (Finset.mem_insert_of_mem hi)
    calc v39phi E (Y a + ∑ i ∈ s, Y i) ≤ v39phi E (Y a) + v39phi E (∑ i ∈ s, Y i) :=
          v39_phi_add E hconv hYa (posSemidef_sum s hYs)
      _ ≤ _ := by linarith [ih hYs]

/-- From states to all positive semidefinite inputs, for a homogeneous positive family. -/
theorem v39_lift
    (E : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B],
      Matrix (A × B) (A × B) ℂ → ℝ)
    {A B A' B' J : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] [Fintype J]
    (Λ : J → Matrix (A × B) (A × B) ℂ → Matrix (A' × B') (A' × B') ℂ)
    (hhom : ∀ j (c : ℂ) X, Λ j (c • X) = c • Λ j X)
    (hst : ∀ ρ, WildeQIT.IsDensityOperator ρ → ensembleAvg E Λ ρ ≤ E ρ)
    (X : Matrix (A × B) (A × B) ℂ) (hX : X.PosSemidef) : ensembleAvg E Λ X ≤ v39phi E X := by
  obtain ⟨eX, ha⟩ := v39_tr hX
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · have hX0 := v39_zero_of_tr hX ha0.symm
    subst hX0
    have h0 : ∀ j, Λ j 0 = 0 := fun j => by
      have := hhom j 0 0; rwa [zero_smul, zero_smul] at this
    rw [v39_avg_eq]; simp [h0, v39_phi_zero]
  set a := X.trace.re
  set ρ := (((a⁻¹ : ℝ) : ℂ) • X) with hρdef
  have hρ : WildeQIT.IsDensityOperator ρ := by
    refine ⟨hX.smul (by exact_mod_cast (inv_pos.mpr ha0).le), ?_⟩
    rw [hρdef, trace_smul, smul_eq_mul, ← eX, ← Complex.ofReal_mul, inv_mul_cancel₀ ha0.ne']; simp
  have hXρ : X = ((a : ℝ) : ℂ) • ρ := by
    rw [hρdef, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ha0.ne']; simp
  have h1 := hst ρ hρ
  rw [v39_avg_eq] at h1 ⊢
  rw [hXρ]
  simp_rw [hhom, v39_phi_smul E a ha0.ne']
  rw [← Finset.mul_sum, ← v39_phi_density E hρ] at *
  exact mul_le_mul_of_nonneg_left h1 ha0.le

theorem v39_instrA_hom {A A' B J : Type} [Fintype A] [Fintype B] [DecidableEq B] {r : ℕ}
    (K : J → Fin r → Matrix A' A ℂ) (j : J) (c : ℂ) (X : Matrix (A × B) (A × B) ℂ) :
    instrA K j (c • X) = c • instrA K j X := by
  simp only [instrA, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul]

theorem v39_instrB_hom {A B B' J : Type} [Fintype A] [DecidableEq A] [Fintype B] {r : ℕ}
    (K : J → Fin r → Matrix B' B ℂ) (j : J) (c : ℂ) (X : Matrix (A × B) (A × B) ℂ) :
    instrB K j (c • X) = c • instrB K j X := by
  simp only [instrB, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul]

theorem v39_instrA_psd {A A' B J : Type} [Fintype A] [Fintype B] [DecidableEq B] [Finite A']
    {r : ℕ} (K : J → Fin r → Matrix A' A ℂ) (j : J) (X : Matrix (A × B) (A × B) ℂ)
    (hX : X.PosSemidef) : (instrA K j X).PosSemidef := by
  unfold instrA
  exact posSemidef_sum _ (fun k _ => hX.mul_mul_conjTranspose_same _)

theorem v39_instrB_psd {A B B' J : Type} [Fintype A] [DecidableEq A] [Fintype B] [Finite B']
    {r : ℕ} (K : J → Fin r → Matrix B' B ℂ) (j : J) (X : Matrix (A × B) (A × B) ℂ)
    (hX : X.PosSemidef) : (instrB K j X).PosSemidef := by
  unfold instrB
  exact posSemidef_sum _ (fun k _ => hX.mul_mul_conjTranspose_same _)

theorem v39_main
    (E : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B],
      Matrix (A × B) (A × B) ℂ → ℝ) (hconv : Conv E) (hloc : LocMon E)
    {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {J : Type} [Fintype J]
    {Λ : J → Matrix (A × B) (A × B) ℂ → Matrix (A' × B') (A' × B') ℂ} (h : IsLOCC J Λ) :
    (∀ j (c : ℂ) X, Λ j (c • X) = c • Λ j X) ∧
    ∀ [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'],
      (∀ j X, X.PosSemidef → (Λ j X).PosSemidef) ∧
      (∀ X, X.PosSemidef → ensembleAvg E Λ X ≤ v39phi E X) := by
  induction h with
  | @localA A₀ A₀' B₀ J₀ iA dA iB dB iA' iJ r K hK =>
    have hhom := v39_instrA_hom (B := B₀) K
    refine ⟨hhom, fun {jA' dA' jB dB'} => ?_⟩
    obtain rfl : jA' = iA' := Subsingleton.elim _ _
    obtain rfl : jB = iB := Subsingleton.elim _ _
    obtain rfl : dB' = dB := Subsingleton.elim _ _
    refine ⟨fun j X hX => v39_instrA_psd K j X hX, ?_⟩
    exact v39_lift E _ hhom (fun ρ hρ => hloc _ _ _ _ _ _ ρ (IsLocalInstr.localA K hK) hρ)
  | @localB A₀ B₀ B₀' J₀ iA dA iB dB iB' iJ r K hK =>
    have hhom := v39_instrB_hom (A := A₀) K
    refine ⟨hhom, fun {jA dA' jB' dB'} => ?_⟩
    obtain rfl : jA = iA := Subsingleton.elim _ _
    obtain rfl : dA' = dA := Subsingleton.elim _ _
    obtain rfl : jB' = iB' := Subsingleton.elim _ _
    refine ⟨fun j X hX => v39_instrB_psd K j X hX, ?_⟩
    exact v39_lift E _ hhom (fun ρ hρ => hloc _ _ _ _ _ _ ρ (IsLocalInstr.localB K hK) hρ)
  | seq Λ M hΛ hM ihΛ ihM =>
    refine ⟨fun ij c X => by dsimp only; rw [ihΛ.1, (ihM ij.1).1], fun {_ _ _ _} => ⟨?_, ?_⟩⟩
    · intro ij X hX
      exact (ihM ij.1).2.1 ij.2 _ (ihΛ.2.1 ij.1 X hX)
    · intro X hX
      rw [v39_avg_eq, Fintype.sum_prod_type]
      calc ∑ i, ∑ j, v39phi E (M i j (Λ i X)) = ∑ i, ensembleAvg E (M i) (Λ i X) := by
            simp_rw [v39_avg_eq]
        _ ≤ ∑ i, v39phi E (Λ i X) :=
            Finset.sum_le_sum (fun i _ => (ihM i).2.2 _ (ihΛ.2.1 i X hX))
        _ = ensembleAvg E Λ X := (v39_avg_eq E Λ X).symm
        _ ≤ v39phi E X := ihΛ.2.2 X hX
  | coarse Λ f hΛ ih =>
    refine ⟨fun j c X => by dsimp only; rw [Finset.smul_sum]; simp_rw [ih.1], fun {_ _ _ _} => ⟨?_, ?_⟩⟩
    · intro j X hX
      exact posSemidef_sum _ (fun i _ => ih.2.1 i X hX)
    · intro X hX
      rw [v39_avg_eq]
      calc ∑ j, v39phi E (∑ i ∈ Finset.univ.filter (fun i => f i = j), Λ i X)
          ≤ ∑ j, ∑ i ∈ Finset.univ.filter (fun i => f i = j), v39phi E (Λ i X) :=
            Finset.sum_le_sum (fun j _ => v39_phi_sum E hconv _ _ (fun i _ => ih.2.1 i X hX))
        _ = ∑ i, v39phi E (Λ i X) := Finset.sum_fiberwise _ _ _
        _ = ensembleAvg E Λ X := (v39_avg_eq E Λ X).symm
        _ ≤ v39phi E X := ih.2.2 X hX

end BipartiteQS.Purification

theorem solution
    (E : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B],
      Matrix (A × B) (A × B) ℂ → ℝ)
    (hconv : BipartiteQS.Purification.Conv E) (hloc : BipartiteQS.Purification.LocMon E) :
    BipartiteQS.Purification.LOCCMon E := by
  intro A B A' B' J _ _ _ _ _ _ _ _ _ Λ ρ hL hρ
  exact ((BipartiteQS.Purification.v39_main E hconv hloc hL).2.2 ρ hρ.1).trans_eq
    (BipartiteQS.Purification.v39_phi_density E hρ)
