-- Prove2me | Theorems.hex_13.hex_7c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TateLocalDualityDegreeTwo_TateLocalDualityDegreeTwoAll_tateDualityTop_of_all
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TateLocalDualityDegreeTwo.TateLocalDualityDegreeTwoAll.tateDualityTop_of_all
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:52:47.084322+00:00
-- url     : https://prove2.me/theorems/137cc989-08ce-4fe5-9939-049a1fec8eac
-- title:
--   Tate Local Duality Degree Two All: tate Duality Top of all
-- statement:
--   The Tate Local Duality Degree Two All construction uses the tate Duality Top of all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/TateLocalDualityTopDegree.lean#L81-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/TateLocalDualityTopDegree.lean#L81-L82

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_d0.hex_e7.Def_Formalism_WeaklyAdmissibleFiltrations_StatementTor
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_c9.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TateLocalDualityTopDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TateLocalDualityDegreeTwo
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.IndefiniteRowSideFullHecke.TateLocalDualityDegreeTwo.TateLocalDualityDegreeTwoAll.tateDualityTop_of_all {D : D7} (h : TateLocalDualityDegreeTwoAll D) : TateLocalDualityDegreeTwoGood D := by sorry
