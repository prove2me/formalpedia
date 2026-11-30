-- Prove2me | solution 1 for GlobalTheory.Grow.evalV_finCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:00:12.745042+00:00
-- url     : https://prove2.me/submissions/1fdf8f4c-4dbe-4411-9fa0-408692d15176

import Mathlib
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_e3.hex_53.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFinNormComparison
import Theorems.hex_45.hex_75.Thm_GlobalTheory_Grow_evalV_repr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Grow
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open GlobalTheory.AdelicU (absFin absBar finEmb FvBar compFin compInf htFin htInf normFin)
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies (infHt finHt finNorm finCoord)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} (V : HSp D)
namespace GlobalTheory.Grow
theorem _root_.solution (v : HeightOneSpectrum (𝓞 D.host.F)) (g : GA D V) (i j : Fin V.rank)
    (k : Fin (Module.finrank D.host.F D.host.E)) :
    Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV D.host.F v (finCoord D (finMat D.sp.cm.sig V.gram g i j) k) =
      (Algebra.TensorProduct.basis (Fv D.host.F v) (Module.finBasis D.host.F D.host.E)).repr
        (compFin D.host.F D.host.E v ((Formalism.L2.Theta.matHom V g).1 i j)) k :=
  evalV_repr (Module.finBasis D.host.F D.host.E) v ((Formalism.L2.Theta.matHom V g).1 i j) k
end GlobalTheory.Grow
