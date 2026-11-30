-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartAlg.flat_of_etale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:36:53.608701+00:00
-- url     : https://prove2.me/submissions/63118566-016d-4da9-a1e6-8e48d5fa2e25

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartAlg
variable {O R G : Type} [CommRing O] [CommRing R] [CommRing G] [Algebra O R] [Algebra O G]
namespace GlobalTheory.CompanionTheory.ChartAlg
theorem _root_.solution {d : ℕ} (t : Fin d → G)
    (h : (MvPolynomial.eval₂Hom (algebraMap O G) t : MvPolynomial (Fin d) O →+* G).Etale) :
    Module.Flat O G := by
  let f : MvPolynomial (Fin d) O →+* G := MvPolynomial.eval₂Hom (algebraMap O G) t
  have h' : f.Etale := h
  algebraize [f]
  have : IsScalarTower O (MvPolynomial (Fin d) O) G := .of_algebraMap_eq' (by
    ext a
    simp [RingHom.algebraMap_toAlgebra, f, MvPolynomial.algebraMap_eq])
  exact Module.Flat.trans O (MvPolynomial (Fin d) O) G
end GlobalTheory.CompanionTheory.ChartAlg
