-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh_filq_ainfMap___cd34c71135d2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:20:58.868651+00:00
-- url     : https://prove2.me/submissions/ff5c2491-fc5f-4deb-a590-1b55cdc20632

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Theorems.hex_02.hex_d3.Thm_P2M_PositivityTheory_LocInh_filq_tiltMap__1_996341a543f8
import Theorems.hex_56.hex_64.Thm_PositivityTheory_LocInh_frob_ainfMap_teich


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
namespace PositivityTheory.LocInh
theorem _root_.solution (AI : LocAinf l P) :
    Per6.ainfMap l AI.ξ = AInf.xi (K := ℂ_[l]) (Per6.tiltMap l AI.ε) := by
  rw [LocAinf.ξ, map_sum, AInf.xi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, frob_ainfMap_teich, filq_tiltMap_ε1]
end PositivityTheory.LocInh
