-- Prove2me | solution 1 for GlobalTheory.UnipLevi.scalars_third_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:26.239624+00:00
-- url     : https://prove2.me/submissions/abcc3419-29b8-4c2b-919f-ba545bac2d5e

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_91.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentLeviMatrixActionIdentity
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.UnipLevi
open Formalism.UG
variable {R : Type} [CommRing R]
namespace GlobalTheory.UnipLevi
theorem _root_.solution {D : D7} : (3 : AE D) * algebraMap D.host.F (AE D) (1 / 3) = 1 ∧
    (2 : AE D) * algebraMap D.host.F (AE D) (1 / 2) = 1 ∧
    Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF D.host.F) D.sp.cm.sig (algebraMap D.host.F (AE D) (1 / 3)) =
      algebraMap D.host.F (AE D) (1 / 3) := by
  refine ⟨?_, ?_, AlgHom.commutes (Algebra.TensorProduct.map (AlgHom.id D.host.F (AF D.host.F)) D.sp.cm.sig) _⟩
  · rw [← map_ofNat (algebraMap D.host.F (AE D)) 3, ← map_mul, show (3 : D.host.F) * (1 / 3) = 1 by norm_num, map_one]
  · rw [← map_ofNat (algebraMap D.host.F (AE D)) 2, ← map_mul, show (2 : D.host.F) * (1 / 2) = 1 by norm_num, map_one]
end GlobalTheory.UnipLevi
