-- Prove2me | Theorems.hex_13.hex_15.Thm_GlobalTheory_T_integral_dbar_cutoff_mul_form_eq_zero_local_stokes
-- name    : GlobalTheory.T.integral_dbar_cutoff_mul_form_eq_zero_local_stokes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:22:34.549214+00:00
-- url     : https://prove2.me/theorems/13155d00-29a0-5321-b8e2-e4453db52653
-- title:
--   T: integral dbar cutoff mul form eq zero local stokes
-- statement:
--   The T construction uses the integral dbar cutoff mul form eq zero local stokes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDbarCutoffMulFormEqZeroLocalStokesStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDbarCutoffMulFormEqZeroLocalStokesStatement.lean#L9-L10

import Mathlib
import Definitions.hex_de.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDbarCutoffMulFormEqZeroLocalStokes
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_ef.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDbarCutoffMulFormEqZeroLocalStokesStatement
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_51.hex_8c.Thm_GlobalTheory_ZJ_TestNorm_IsRigNorm_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix MeasureTheory
open GlobalTheory.HermFrame
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_dbar_cutoff_mul_form_eq_zero_local_stokes : ∀ {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {n : ℕ} (A : GlobalTheory.CxForm.HolAtlas M n) (γ : A.Fld) (χ : M → ℝ) (i : A.ι), A.IsForm γ → A.SmoothOn univ (fun y => (χ y : ℂ)) → tsupport χ ⊆ (A.e i).source → A.integral (A.dbar (A.fn χ * γ)) = 0 := by sorry
