-- Prove2me | Theorems.hex_2c.hex_37.Thm_GlobalTheory_CompanionTheory_RgExhUnit_cas_apply_of_scalChar
-- name    : GlobalTheory.CompanionTheory.RgExhUnit.cas_apply_of_scalChar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:04:29.880776+00:00
-- url     : https://prove2.me/theorems/2c37d7af-7256-533f-b451-f2d4a6317026
-- title:
--   Rg Exh Unit: cas apply of scal Char
-- statement:
--   The Rg Exh Unit construction uses the cas apply of scal Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CasApplyOfScalChar.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CasApplyOfScalChar.lean#L15-L27

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_23.hex_6d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TraceElementsActByGelfandValues
import Definitions.hex_2e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfValTwoEqCvalR
import Definitions.hex_e4.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CasApplyOfScalChar
import Theorems.hex_57.hex_70.Thm_Formalism_REAL_rhoStd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open Formalism.REAL (GlRel IsUnitary KHighest Cas etr epow)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhUnit

theorem GlobalTheory.CompanionTheory.RgExhUnit.cas_apply_of_scalChar {n : ℕ} (V : Type) [AddCommGroup V] [Module ℂ V]
    (E : Fin n → Fin n → Module.End ℂ V) (hE : GlRel E) (χ : Fin n → ℂ)
    (hS : CompanionTheory.RgExh.ScalChar ⟨V, E, hE⟩ χ) (u : V) :
    Cas E u = (∑ a, χ a * χ a -
      ∑ a, ((Formalism.QuantumDeterminants.rhoStd n a : ℝ) : ℂ) * ((Formalism.QuantumDeterminants.rhoStd n a : ℝ) : ℂ)) • u := by sorry
