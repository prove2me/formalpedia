-- Prove2me | Theorems.hex_28.hex_ff.Thm_GlobalTheory_UnitaryDecomp_continuous_coeff
-- name    : GlobalTheory.UnitaryDecomp.continuous_coeff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:42:42.068505+00:00
-- url     : https://prove2.me/theorems/28ff392f-ac09-5e24-8cdd-8dafb07794a4
-- title:
--   Unitary Decomp: continuous coeff
-- statement:
--   The Unitary Decomp construction uses the continuous coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AutFormDefiniteUnitaryEqSumPolynomialMulAutForm.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AutFormDefiniteUnitaryEqSumPolynomialMulAutForm.lean#L84-L88

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_de.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DefiniteUnitaryRealApproxAndFiniteInfiniteSplit
import Definitions.hex_54.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RightFiniteMemPoly
import Definitions.hex_91.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AutFormDefiniteUnitaryEqSumPolynomialMulAutForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.UnitaryDecomp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.UnitaryDecomp.continuous_coeff {φ : UA E n → ℂ} (hφ : IsAutFormU φ) (l : infSpan φ →ₗ[ℂ] ℂ) :
    Continuous fun k : infU E n => l ⟨RU E n k φ, mem_infSpan φ k⟩ := by sorry
