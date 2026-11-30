-- Prove2me | Theorems.hex_31.hex_5b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TateLocalDualityDegreeTwo_fracModIntTwist_mk
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TateLocalDualityDegreeTwo.fracModIntTwist_mk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:44:58.354519+00:00
-- url     : https://prove2.me/theorems/315b9db6-e292-5027-9936-645e50fce94a
-- title:
--   Tate Local Duality Degree Two: frac Mod Int Twist mk
-- statement:
--   The Tate Local Duality Degree Two construction uses the frac Mod Int Twist mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/TateLocalDualityTopDegree.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/TateLocalDualityTopDegree.lean#L60-L64

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_d0.hex_e7.Def_Formalism_WeaklyAdmissibleFiltrations_StatementTor
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_c9.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TateLocalDualityTopDegree
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.TateLocalDualityDegreeTwo.fracModIntTwist_mk (P : LocPrime l) (K LL : FinExt l) (g : ↥(GK K)) (x : ↥LL.1) :
    fracModIntTwist P K LL g (FracModInt.mk LL x) =
      FracModInt.mk LL (algebraMap ℚ_[l] ↥LL.1 (((P.PD K).χ g : ℚ_[l]ˣ) : ℚ_[l]) * x) := by sorry
