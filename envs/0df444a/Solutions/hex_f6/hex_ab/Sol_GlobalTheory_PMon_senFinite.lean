-- Prove2me | solution 1 for GlobalTheory.PMon.senFinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:34:26.078266+00:00
-- url     : https://prove2.me/submissions/d96c7a60-cc10-43a1-922c-6cd4c806cc65

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_06.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenFiniteOfNoTower
import Definitions.hex_35.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfMemInertia
import Definitions.hex_c7.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenAdmissibleRepresentationFiniteInertia
import Theorems.hex_4d.hex_48.Thm_GlobalTheory_PMon_Ram_noTower
import Theorems.hex_3c.hex_ab.Thm_GlobalTheory_PMon_Ram_senFinite_of_noTower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon
namespace GlobalTheory.PMon
theorem _root_.solution : SenFinite := GlobalTheory.PMon.Ram.senFinite_of_noTower GlobalTheory.PMon.Ram.noTower
end GlobalTheory.PMon
