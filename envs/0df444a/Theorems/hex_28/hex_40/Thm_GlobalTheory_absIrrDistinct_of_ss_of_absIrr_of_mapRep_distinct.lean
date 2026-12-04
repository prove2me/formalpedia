-- Prove2me | Theorems.hex_28.hex_40.Thm_GlobalTheory_absIrrDistinct_of_ss_of_absIrr_of_mapRep_distinct
-- name    : GlobalTheory.absIrrDistinct_of_ss_of_absIrr_of_mapRep_distinct
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:31:58.092592+00:00
-- url     : https://prove2.me/theorems/28407d0d-21c6-58c0-9781-e3f7c9f38514
-- title:
--   Global Theory: abs Irr Distinct of ss of abs Irr of map Rep distinct
-- statement:
--   The Global Theory construction uses the abs Irr Distinct of ss of abs Irr of map Rep distinct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrrDistinctOfSsOfAbsIrrOfMapRepDistinct.lean#L12-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrrDistinctOfSsOfAbsIrrOfMapRepDistinct.lean#L12-L37

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_1d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRestrictEqTopOfAbsIrrSubStatement
import Definitions.hex_e8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleMatrixRepIsInternalIrreducibleStatement
import Definitions.hex_58.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsoSubSpanExtensionOfScalarsStatement
import Definitions.hex_4d.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanExtendScalarsInfEqBotOfInfEqBotStatement
import Definitions.hex_5e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IrreducibleSpanAfterMap
import Definitions.hex_6f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrrDistinctOfSsOfAbsIrrOfMapRepDistinct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory

theorem GlobalTheory.absIrrDistinct_of_ss_of_absIrr_of_mapRep_distinct :
    ∀ {k Γ : Type} [Field k] [Group Γ] {L : Type} [Field L] (f : k →+* L) {a : ℕ}
      (ρ : Γ →* GL (Fin a) k), IsSSRep ρ → (∀ W, IsIrrSub ρ W → AbsIrrSub ρ W) →
      (∀ W₁ W₂, IsIrrSub (mapRep f ρ) W₁ → IsIrrSub (mapRep f ρ) W₂ → W₁ ⊓ W₂ = ⊥ →
        ¬ IsoSub (mapRep f ρ) W₁ W₂) →
      AbsIrrDistinct (matRep ((Units.coeHom _).comp ρ)) := by sorry
