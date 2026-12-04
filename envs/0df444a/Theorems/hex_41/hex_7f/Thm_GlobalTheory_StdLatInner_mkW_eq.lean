-- Prove2me | Theorems.hex_41.hex_7f.Thm_GlobalTheory_StdLatInner_mkW_eq
-- name    : GlobalTheory.StdLatInner.mkW_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:25:06.437767+00:00
-- url     : https://prove2.me/theorems/417f256d-91da-5211-bc66-1b9f79968df0
-- title:
--   Std Lat Inner: mk W eq
-- statement:
--   The Std Lat Inner construction uses the mk W eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsInnerLatticeImageFrameQuotient.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsInnerLatticeImageFrameQuotient.lean#L50-L54

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_2e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsInnerLatticeImageFrameQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.StdLatInner
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)

theorem GlobalTheory.StdLatInner.mkW_eq {r : ℕ} (f : Fin (r + 1) → V) (x x' : ↥(H.perp (H.X f))) :
    H.mkW f x = H.mkW f x' ↔ (x : V) - x' ∈ H.X f := by sorry
