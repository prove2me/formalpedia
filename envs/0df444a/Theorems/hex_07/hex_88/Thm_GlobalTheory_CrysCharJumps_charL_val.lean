-- Prove2me | Theorems.hex_07.hex_88.Thm_GlobalTheory_CrysCharJumps_charL_val
-- name    : GlobalTheory.CrysCharJumps.charL_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:54:05.68597+00:00
-- url     : https://prove2.me/theorems/07888ef5-da59-54b1-9e73-46de4b9d080b
-- title:
--   Crys Char Jumps: char L val
-- statement:
--   The Crys Char Jumps construction uses the char L val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineCharactersGivenJumpsUnramifiedTwists.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineCharactersGivenJumpsUnramifiedTwists.lean#L25-L27

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_0e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineTwistCrystallineCharacterJumpsShift
import Definitions.hex_51.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysInvAndHodgeTateJumpsNegStatement
import Definitions.hex_f9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystallineCharJumpOneStatement
import Definitions.hex_d4.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedCharIsCrystallineHodgeTateZeroStatement
import Definitions.hex_24.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCharactersGivenJumpsUnramifiedTwists
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.CrysCharJumps
open Classical
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (K LL : FinExt l)
variable {P K LL}

theorem GlobalTheory.CrysCharJumps.charL_val (χ : ↥(GK K) →* (↥(OL LL))ˣ) (g : ↥(GK K)) :
    ((Formalism.MainNotions.tableLineDegreeTwo.charL (LL := ↥LL.1) χ g : (↥LL.1)ˣ) : ↥LL.1) =
      algebraMap ↥(OL LL) ↥LL.1 ((χ g : (↥(OL LL))ˣ) : ↥(OL LL)) := by sorry
