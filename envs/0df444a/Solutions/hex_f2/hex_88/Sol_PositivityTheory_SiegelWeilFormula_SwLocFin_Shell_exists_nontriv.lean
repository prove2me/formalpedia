-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.Shell.exists_nontriv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:27:10.31526+00:00
-- url     : https://prove2.me/submissions/fff1cdbd-cc7c-41e6-9181-9e4a5d29cf40

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_db.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellInv
import Definitions.hex_a7.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellNu
import Definitions.hex_b4.hex_28.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_SetIntegralCharEqZero
import Theorems.hex_62.hex_6b.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_exists_nM_eq
import Theorems.hex_f8.hex_ff.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_nM_single_le
import Theorems.hex_4f.hex_d8.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_nM_mul
import Theorems.hex_2f.hex_59.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_psiV_ne_one
import Theorems.hex_30.hex_56.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_trace_ge
import Theorems.hex_dd.hex_7a.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nA_smul
import Theorems.hex_78.hex_76.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_nonneg
import Theorems.hex_1d.hex_bb.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_psiV_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
open PositivityTheory.SiegelWeilFormula.SwLocFin.Shell
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {σ : E →ₐ[F] E}
variable (v)
theorem solution (σ : E →ₐ[F] E) (hcm : IsCMExt F E σ) {ψ : AddChar (AF F) ℂ} (hψ : IsCharAF F ψ) {n : ℕ}
    (T : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) (hT : IsUnit T.det) :
    ∃ C > 0, ∀ b : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), 0 < nM v b → ∀ r : ℝ, C ≤ r * nM v b →
      ∃ x₀ : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), nM v x₀ ≤ r ∧
        psiV F ψ v (-Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (Matrix.trace (T * b * x₀))) ≠ 1 := by
  obtain ⟨y₀, hy₀⟩ := exists_psiV_ne_one (v := v) hcm hψ
  obtain ⟨c, hc, htr⟩ := exists_trace_ge (E := E) v
  obtain ⟨Cm, hCm, hm⟩ := exists_nM_mul (E := E) v n n n
  obtain ⟨Ti, hTi'⟩ : ∃ Ti : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), Ti * T = 1 := ⟨T⁻¹, Matrix.nonsing_inv_mul _ hT⟩
  have hy0 : y₀ ≠ 0 := by rintro rfl; exact hy₀ (psiV_zero ψ)
  have hny0 : 0 < ‖y₀‖ := norm_pos_iff.2 hy0
  have hTi := nM_nonneg (v := v) Ti
  have hCT : 0 < Cm * nM v Ti + 1 := by have := mul_nonneg hCm hTi; linarith
  have hC0 : 0 < ‖y₀‖ * (Cm * nM v Ti + 1) / c := div_pos (mul_pos hny0 hCT) hc
  refine ⟨‖y₀‖ * (Cm * nM v Ti + 1) / c, hC0, fun b hb r hr => ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), T * b = Y := ⟨_, rfl⟩
  have hTb0 := nM_nonneg (v := v) Y
  have hTb : nM v b ≤ (Cm * nM v Ti + 1) * nM v Y := by
    have e : Ti * Y = b := by rw [← hY, ← Matrix.mul_assoc, hTi', Matrix.one_mul]
    have h1 : nM v (Ti * Y) ≤ Cm * nM v Ti * nM v Y := hm _ _
    rw [e] at h1
    nlinarith
  have hpos : 0 < nM v Y := by
    by_contra h
    have h0 : nM v Y = 0 := le_antisymm (not_lt.1 h) hTb0
    rw [h0, mul_zero] at hTb
    linarith
  rw [hY]
  obtain ⟨i, j, hij⟩ := exists_nM_eq Y hpos
  obtain ⟨a', ha', hge⟩ := htr (Y i j)
  rw [hij] at hge
  have hτpos : 0 < ‖Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (a' * Y i j)‖ :=
    lt_of_lt_of_le (mul_pos hc hpos) hge
  have hτ : Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (a' * Y i j) ≠ 0 := norm_pos_iff.1 hτpos
  obtain ⟨τ, hτdef⟩ : ∃ τ, Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (a' * Y i j) = τ := ⟨_, rfl⟩
  rw [hτdef] at hτpos hτ hge
  refine ⟨Matrix.single j i ((-y₀ / τ) • a'), ?_, ?_⟩
  · refine (nM_single_le j i _).trans ?_
    rw [nA_smul, norm_div, norm_neg]
    have h1 : ‖y₀‖ / ‖τ‖ * nA v a' ≤ ‖y₀‖ / ‖τ‖ := mul_le_of_le_one_right (div_nonneg hny0.le hτpos.le) ha'
    refine h1.trans ?_
    rw [div_le_iff₀ hτpos]
    have k2 : ‖y₀‖ * (Cm * nM v Ti + 1) ≤ r * nM v b * c := by
      rw [div_le_iff₀ hc] at hr; linarith
    have hr0 : 0 ≤ r := by
      by_contra h
      have : r * nM v b < 0 := mul_neg_of_neg_of_pos (not_le.1 h) hb
      linarith
    have k3 : r * nM v b * c ≤ r * ((Cm * nM v Ti + 1) * nM v Y) * c := by gcongr
    have k4 : ‖y₀‖ ≤ r * nM v Y * c := by
      have : ‖y₀‖ * (Cm * nM v Ti + 1) ≤ (r * nM v Y * c) * (Cm * nM v Ti + 1) := by nlinarith
      exact le_of_mul_le_mul_right this hCT
    calc ‖y₀‖ ≤ r * (c * nM v Y) := by linarith
      _ ≤ r * ‖τ‖ := mul_le_mul_of_nonneg_left hge hr0
  · have htrace : Matrix.trace (Y * Matrix.single j i ((-y₀ / τ) • a')) = Y i j * ((-y₀ / τ) • a') := by
      rw [Matrix.trace_mul_single]; simp [mul_comm]
    rw [htrace, mul_smul_comm, map_smul, mul_comm (Y i j) a', hτdef, smul_eq_mul,
      div_mul_cancel₀ _ hτ, neg_neg]
    exact hy₀
