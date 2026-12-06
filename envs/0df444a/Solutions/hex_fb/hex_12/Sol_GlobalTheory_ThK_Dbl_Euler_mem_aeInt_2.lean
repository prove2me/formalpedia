-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.Euler.mem_aeInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:16:16.408159+00:00
-- url     : https://prove2.me/submissions/fd110126-669f-4ccd-a9e6-cc66d7e5c2dd

import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_72.hex_06.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_OrthogonalGroupLemmas
import Definitions.hex_e3.hex_0f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerB
import Theorems.hex_d4.hex_cb.Thm_GlobalTheory_ThK_Dbl_Euler_gen_mem
import Theorems.hex_b4.hex_3d.Thm_GlobalTheory_ThK_Dbl_Euler_aeInt_iff
import Theorems.hex_64.hex_49.Thm_GlobalTheory_ThK_Dbl_Euler_mem_of_lat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Euler
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable {Y : Spc F E n}
namespace GlobalTheory.ThK.Dbl.Euler
theorem _root_.solution (hL : Y.L.IsLattice E) (w : Fin n → AE F E) : w ∈ aeInt Y :=
  mem_of_lat hL _ (fun _ hx => aeInt_iff.2 <| Eventually.of_forall fun v _ ha => gen_mem (idem_mem (ha.2 v)) hx) w
end GlobalTheory.ThK.Dbl.Euler
