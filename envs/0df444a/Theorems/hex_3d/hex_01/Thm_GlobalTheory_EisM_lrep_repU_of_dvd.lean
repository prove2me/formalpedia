-- Prove2me | Theorems.hex_3d.hex_01.Thm_GlobalTheory_EisM_lrep_repU_of_dvd
-- name    : GlobalTheory.EisM.lrep_repU_of_dvd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:57:56.841553+00:00
-- url     : https://prove2.me/theorems/3d019c1f-9120-5ebf-8d2d-a973d5fc6e4a
-- title:
--   Eis M: lrep rep U of dvd
-- statement:
--   The Eis M construction uses the lrep rep U of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeULeftRepresentativesLevelChange.lean#L9-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeULeftRepresentativesLevelChange.lean#L9-L113

import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_74.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeULeftRepresentativesLevelChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
open GlobalTheory GlobalTheory.EisM

theorem GlobalTheory.EisM.lrep_repU_of_dvd (M l : ℕ) (hl : l.Prime) (hlM : l ∣ M) :
    LRep M {δ : M2 | δ.det = l ∧ (M : ℤ) ∣ δ 1 0 ∧ ¬ (l : ℤ) ∣ δ 0 0} (repU l) := by sorry
