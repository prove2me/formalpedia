-- Prove2me | Theorems.hex_1d.hex_e3.Thm_GlobalTheory_T_absIrrDistinct_of_isSS_absIrr_mapRep_nonIso
-- name    : GlobalTheory.T.absIrrDistinct_of_isSS_absIrr_mapRep_nonIso
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:16:14.245097+00:00
-- url     : https://prove2.me/theorems/1de34b56-b6cb-5be0-b681-0b65f4c72260
-- title:
--   T: abs Irr Distinct of is SS abs Irr map Rep non Iso
-- statement:
--   The T construction uses the abs Irr Distinct of is SS abs Irr map Rep non Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrrDistinctOfSsOfAbsIrrOfMapRepDistinctStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrrDistinctOfSsOfAbsIrrOfMapRepDistinctStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrrDistinctOfSsOfAbsIrrOfMapRepDistinct
import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_a6.hex_77.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrrDistinctOfSsOfAbsIrrOfMapRepDistinctStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.absIrrDistinct_of_isSS_absIrr_mapRep_nonIso : ∀ {k Γ : Type} [Field k] [Group Γ] {L : Type} [Field L] (f : k →+* L) {a : ℕ} (ρ : Γ →* GL (Fin a) k), IsSSRep ρ → (∀ W, IsIrrSub ρ W → AbsIrrSub ρ W) → (∀ W₁ W₂, IsIrrSub (mapRep f ρ) W₁ → IsIrrSub (mapRep f ρ) W₂ → W₁ ⊓ W₂ = ⊥ → ¬ IsoSub (mapRep f ρ) W₁ W₂) → AbsIrrDistinct (matRep ((Units.coeHom _).comp ρ)) := by sorry
