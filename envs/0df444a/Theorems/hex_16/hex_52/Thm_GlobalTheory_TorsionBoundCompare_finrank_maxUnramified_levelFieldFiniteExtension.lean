-- Prove2me | Theorems.hex_16.hex_52.Thm_GlobalTheory_TorsionBoundCompare_finrank_maxUnramified_levelFieldFiniteExtension
-- name    : GlobalTheory.TorsionBoundCompare.finrank_maxUnramified_levelFieldFiniteExtension
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:58:03.076667+00:00
-- url     : https://prove2.me/theorems/1652ce39-0cd3-56d5-9b76-359b9fede6c8
-- title:
--   Torsion Bound Compare: finrank max Unramified level Field Finite Extension
-- statement:
--   The Torsion Bound Compare construction uses the finrank max Unramified level Field Finite Extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AbsoluteGaloisMemFixingSubgroupMaxUnramified.lean#L505-L513
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AbsoluteGaloisMemFixingSubgroupMaxUnramified.lean#L505-L513

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_bb.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescentStatement
import Definitions.hex_4b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisUniformizerRingStableStatement
import Definitions.hex_ad.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntegersFiniteExtensionOpenStatement
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsoluteGaloisMemFixingSubgroupMaxUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionBoundCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.SelmerFiniteUnramified
open Formalism.MainNotions.LocalSituation
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.TorsionBoundCompare.finrank_maxUnramified_levelFieldFiniteExtension (K : FinExt l) (s : ℕ) (hs : 1 ≤ s) :
    Module.finrank ℚ_[l] ↥(K0 (levelField K s)) = Module.finrank ℚ_[l] ↥(K0 K) := by sorry
