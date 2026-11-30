-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.CC.good_mset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:30:52.38543+00:00
-- url     : https://prove2.me/submissions/af391e02-febc-4ac8-87f2-7766b946ec3b

import Definitions.hex_b5.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_RStabInv
import Definitions.hex_dd.hex_22.Def_Formalism_PeriodIntegrals_ContinuousExpLie
import Definitions.hex_ac.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_MsetOfClosed
import Theorems.hex_49.hex_b1.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_nset_closed
import Theorems.hex_ed.hex_b1.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_uw_closed
import Theorems.hex_cd.hex_5f.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_mset_of_closed
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf Formalism.MainNotions.S.Pv.AmpDDPf.CC
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.AmpDDPf.CC
theorem _root_.solution (L : LocBessel k r) : MeasurableSet {x : PairSp k r | Good L x} := by
  have h1 := mset_of_closed (nset_closed (k := k) (r := r))
  have h2 := mset_of_closed (uw_closed (k := k) (r := r) L.z)
  have h3 := mset_of_closed (uw_closed (k := k) (r := r) L.z')
  exact (h1.preimage measurable_fst.snd).inter ((h1.preimage measurable_snd.snd).inter
    ((h2.preimage measurable_fst.fst).inter (h3.preimage measurable_snd.fst)))
end Formalism.MainNotions.S.Pv.AmpDDPf.CC
