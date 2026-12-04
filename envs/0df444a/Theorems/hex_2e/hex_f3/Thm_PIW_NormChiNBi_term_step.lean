-- Prove2me | Theorems.hex_2e.hex_f3.Thm_PIW_NormChiNBi_term_step
-- name    : PIW.NormChiNBi.term_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:47:35.98295+00:00
-- url     : https://prove2.me/theorems/2ef3f1d7-8dcc-5f6c-952f-5a42fdfc1bdc
-- title:
--   Norm Chi NBi: term step
-- statement:
--   The Norm Chi NBi construction uses the term step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L215-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L215-L242

import Definitions.hex_d6.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNCut
import Definitions.hex_de.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterNormMatrixInverse_FmatMulInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open PIW PIW.NormChiNBi
variable (I : AutInst)

theorem PIW.NormChiNBi.term_step (g : ℕ) {κ k₁ k₂ : I.Gf} (hκ : κ ∈ I.Kset) (h₁ : k₁ ∈ I.Kset) (h₂ : k₂ ∈ I.Kset)
    {f v : VA I} (hf : f ∈ I.Lf) (hv : v ∈ I.Lf)
    (c₁ : InAt I g g (I.fmat k₁⁻¹ *ᵥ f - f)) (c₂ : InAt I g g (I.fmat k₂ *ᵥ v - v)) :
    ∃ t ∈ IntAf I.F I.E, hA I f (I.fmat (k₁ * κ * k₂) *ᵥ v) =
      hA I f (I.fmat κ *ᵥ v) + (g : I.E ⊗[I.F] Af I.F) * t := by sorry
