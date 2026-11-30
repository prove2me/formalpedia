-- Prove2me | solution 1 for Formalism.GradedWeylDivisibility.highestWeightVectorMem
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T06:55:23.688395+00:00
-- url     : https://prove2.me/submissions/87eae7e8-3a72-475f-aec9-82d4ad498459

import Definitions.hex_6e.hex_60.Def_Formalism_GradedWeylDivisibility_StatementA
import Definitions.hex_5a.hex_18.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LBidetLemmas
import Definitions.hex_86.hex_06.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LBidetMinor
import Definitions.hex_bf.hex_d2.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_SumIcoTsubTelescope
import Theorems.hex_7f.hex_b5.Thm_Formalism_GradedWeylDivisibility_hw_weight_eq
import Theorems.hex_07.hex_e3.Thm_Formalism_GradedWeylDivisibility_lpMinor_mem
import Theorems.hex_4b.hex_34.Thm_Formalism_GradedWeylDivisibility_dualWeyl_of_eq
import Theorems.hex_e5.hex_6d.Thm_Formalism_GradedWeylDivisibility_dualWeyl_pow
import Theorems.hex_c0.hex_fd.Thm_Formalism_GradedWeylDivisibility_dualWeyl_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.GradedWeylDivisibility
namespace Formalism.GradedWeylDivisibility
theorem _root_.solution : HWMem := by
  unfold HWMem
  intro R _ r n hn ν hν
  unfold hw
  refine dualWeyl_of_eq ?_ (hw_weight_eq ν hν)
  exact dualWeyl_prod Finset.univ
    (fun s : Fin n => (ν s - nuNext ν s) • initW n (s.val + 1))
    (fun s : Fin n =>
      lpMinor R (s.val + 1) (by omega) (by omega) ^ (ν s - nuNext ν s))
    (fun s _ => dualWeyl_pow (lpMinor_mem _ _ _) _)
end Formalism.GradedWeylDivisibility
