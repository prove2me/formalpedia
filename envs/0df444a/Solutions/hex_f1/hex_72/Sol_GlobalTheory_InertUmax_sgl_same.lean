-- Prove2me | solution 1 for GlobalTheory.InertUmax.sgl_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:53:49.596839+00:00
-- url     : https://prove2.me/submissions/0f920244-7ae0-4473-8be3-0e84623b0081

import Definitions.hex_5f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GEquivIntL
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial Formalism.UG GlobalTheory.SatInd
noncomputable section
open TensorProduct
open GlobalTheory GlobalTheory.InertUmax
variable (L : Type) [Field L] [NumberField L] [IsCMField L]
omit [IsCMField L]
namespace GlobalTheory.InertUmax
theorem _root_.solution (v : HeightOneSpectrum (𝓞 (maximalRealSubfield L)))
    (r : v.adicCompletion (maximalRealSubfield L)) : sgl L v r v = r := by
  classical
  exact Pi.single_eq_same (M := fun w : HeightOneSpectrum (𝓞 (maximalRealSubfield L)) =>
      w.adicCompletion (maximalRealSubfield L)) v r
end GlobalTheory.InertUmax
