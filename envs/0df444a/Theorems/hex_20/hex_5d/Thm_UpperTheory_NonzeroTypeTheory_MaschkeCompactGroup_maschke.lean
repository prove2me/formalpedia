-- Prove2me | Theorems.hex_20.hex_5d.Thm_UpperTheory_NonzeroTypeTheory_MaschkeCompactGroup_maschke
-- name    : UpperTheory.NonzeroTypeTheory.MaschkeCompactGroup.maschke
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:36:33.065287+00:00
-- url     : https://prove2.me/theorems/205dc390-e337-5562-9a27-ca2f5034284a
-- title:
--   Maschke Compact Group: maschke
-- statement:
--   The Maschke Compact Group construction uses the maschke property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/MaschkeCompactGroup.lean#L17-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/MaschkeCompactGroup.lean#L17-L73

import Definitions.hex_33.hex_61.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_SmoothRepIrreducibleSubcontainingVector
import Definitions.hex_6e.hex_03.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_MaschkeCompactGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.NonzeroTypeTheory UpperTheory.NonzeroTypeTheory.MaschkeCompactGroup
variable {K : Type} [Group K] {m : ℕ}

theorem UpperTheory.NonzeroTypeTheory.MaschkeCompactGroup.maschke [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    (V : Representation ℂ K (Fin m → ℂ)) (hs : GlobalTheory.PRep.IsSmooth V)
    (U : Submodule ℂ (Fin m → ℂ)) (hU : ∀ k, ∀ u ∈ U, V k u ∈ U) :
    ∃ S : Submodule ℂ (Fin m → ℂ), IsCompl U S ∧ ∀ k, ∀ s ∈ S, V k s ∈ S := by sorry
