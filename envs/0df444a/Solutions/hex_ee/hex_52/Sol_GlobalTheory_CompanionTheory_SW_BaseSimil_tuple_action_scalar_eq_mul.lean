-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.BaseSimil.tuple_action_scalar_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:26:45.512578+00:00
-- url     : https://prove2.me/submissions/fe11fe47-ac7c-4100-8153-c0a05a549775

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_c4.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureOfCongruentForm
import Definitions.hex_e0.hex_7c.Def_Development_WeilBound_CoreStatements_ThetaDilations_EulerMove
import Definitions.hex_35.hex_11.Def_Development_WeilBound_CoreStatements_ThetaDilations_SdTransport
import Definitions.hex_e1.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimilitudeInvariance
import Definitions.hex_4f.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaMeasureIndependentChoices
import Definitions.hex_2b.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaMeasureSimilitude
import Definitions.hex_cb.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimilitudeOfScalarFormula
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.BaseSimil
open PositivityTheory.Rg.Base1 PositivityTheory.SiegelWeilFormula.Densx
variable {F E : Type} [Field F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.SW.BaseSimil
theorem _root_.solution (R : Type) [CommRing R] [Algebra F R] (x : E) (hx : x ≠ 0) :
    actTup R (bc (inclR R) (g1 x hx)) =
      fun (X : Fin 1 → Fin 1 → R ⊗[F] E) a i => inclR R x * X a i := by
  funext X a i
  have hi : ∀ j : Fin 1, j = i := fun j => Subsingleton.elim _ _
  have h1 : ((bc (inclR R) (g1 x hx) : GL (Fin 1) (R ⊗[F] E)) : Matrix (Fin 1) (Fin 1) (R ⊗[F] E)) i 0 = inclR R x := rfl
  change ∑ j, ((bc (inclR R) (g1 x hx) : GL (Fin 1) (R ⊗[F] E)) : Matrix (Fin 1) (Fin 1) (R ⊗[F] E)) i j * X a j = _
  rw [Fin.sum_univ_one, h1, Subsingleton.elim i 0]
end GlobalTheory.CompanionTheory.SW.BaseSimil
