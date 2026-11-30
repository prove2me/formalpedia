-- Prove2me | solution 1 for GlobalTheory.ConjAutProps.aut_mem_GfC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:21:07.33013+00:00
-- url     : https://prove2.me/submissions/1c9cf568-00b9-4f41-8b06-2d937124f2cc

import Mathlib
import Definitions.hex_55.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_SymplecticTensorMeasures
import Definitions.hex_df.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegralTransport
import Definitions.hex_e4.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousConjA
import Theorems.hex_d4.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SymplecticTensorMeasures_cA_cA
import Theorems.hex_e5.hex_af.Thm_GlobalTheory_LocWCompare_infPart_cA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures (cE cE_cE cA_inc cA_cA ConjIsom conj_map_mem_unitaryGroup)
open GlobalTheory.LocWCompare
open scoped TensorProduct
open GlobalTheory GlobalTheory.ConjAutProps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
namespace GlobalTheory.ConjAutProps
theorem _root_.solution (s : ConjIsom V) {k : GA D V} (hk : k ∈ GfC V) : s.aut k ∈ GfC V := by
  have hk' : Formalism.UG.bc (infPart D) (matHom V k) = 1 := hk
  have h2 : Formalism.UG.bc (infPart D) (cG D _ (matHom V k)) = 1 := by
    apply Units.ext
    have h3 : (mt V k).map (infPart D) = 1 := congrArg Units.val hk'
    have h4 : ((mt V k).map (cA D)).map (infPart D) =
        ((mt V k).map (infPart D)).map (sigR (Ainf D.host.F) D.sp.cm.sig) := by
      funext i j; exact infPart_cA _
    change ((mt V k).map (cA D)).map (infPart D) = 1
    rw [h4, h3, Matrix.map_one _ (map_zero _) (map_one _)]
  change Formalism.UG.bc (infPart D) (matHom V (s.aut k)) = 1
  rw [matHom_aut, map_mul, map_mul, h2, map_inv, mul_one, mul_inv_cancel]
end GlobalTheory.ConjAutProps
