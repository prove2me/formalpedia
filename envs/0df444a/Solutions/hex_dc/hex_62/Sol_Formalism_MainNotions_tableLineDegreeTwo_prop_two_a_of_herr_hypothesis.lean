-- Prove2me | solution 1 for Formalism.MainNotions.tableLineDegreeTwo.prop_two_a_of_herr_hypothesis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:32:21.169046+00:00
-- url     : https://prove2.me/submissions/e0ac2d83-4d4c-486d-8695-af5d4f5ebd79

import Mathlib
import Definitions.hex_7b.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSemisimpleLocalOfConsequences
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_d0.hex_e7.Def_Formalism_WeaklyAdmissibleFiltrations_StatementTor
import Definitions.hex_80.hex_a1.Def_Formalism_FrobeniusContraction_HighestWeightResidueAvoids
import Definitions.hex_30.hex_5a.Def_Formalism_FrobeniusContraction_StatementTop
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Theorems.hex_13.hex_6a.Thm_Formalism_MainNotions_tableLineDegreeTwo_prop_two_a_of_herr_lattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module TensorProduct Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.tableLineDegreeTwo
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.tableLineDegreeTwo
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (h : adm16 D HW F) (l : ℕ) [Fact l.Prime] (K LL : FinExt l)
    (hA : CaseA K LL) (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) :
    Formalism.MainNotions.DeltaInvariantLattices.p2aK ((HW l).W K 1 LL hA.2.2) T :=
  prop_two_a_of_herr_lattice _ (h l K LL hA) T
end Formalism.MainNotions.tableLineDegreeTwo
