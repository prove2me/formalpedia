-- Prove2me | Theorems.hex_15.hex_9b.Thm_CrystallineSemistableComparison_SheafSectionLemmas_isSheaf_types
-- name    : CrystallineSemistableComparison.SheafSectionLemmas.isSheaf_types
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:08:26.647822+00:00
-- url     : https://prove2.me/theorems/159b7a18-3107-5d23-b6e6-82baca2aeb5d
-- title:
--   Sheaf Section Lemmas: is Sheaf types
-- statement:
--   The Sheaf Section Lemmas construction uses the is Sheaf types property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/SheafSectionLemmas.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/SheafSectionLemmas.lean#L33-L34

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_ef.hex_50.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_SheafSectionLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open CrystallineSemistableComparison CrystallineSemistableComparison.SheafSectionLemmas
open GlobalTheory.EtC
variable {R : Type} [CommRing R]

theorem CrystallineSemistableComparison.SheafSectionLemmas.isSheaf_types (G : Shv R) : Presieve.IsSheaf Scheme.etaleTopology (G.obj ⋙ forget _) := by sorry
