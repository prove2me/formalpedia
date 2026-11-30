-- Prove2me | solution 1 for GlobalTheory.RedCharpoly.equivQuotTensor_modRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:48:16.859126+00:00
-- url     : https://prove2.me/submissions/51e8caf3-8d8e-4841-8458-be3a5212b82f

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthOfFiniteDimensional
import Definitions.hex_80.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BrauerNesbittSemisimpleMatrixRepresentationsStatement
import Definitions.hex_be.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SameSSModRepLatRepIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RedCharpoly
namespace GlobalTheory.RedCharpoly
theorem _root_.solution {O G N : Type} [CommRing O] [Group G] [AddCommGroup N] [Module O N]
    (α : Representation O G N) (c : O) (g : G) (x : QuotSMulTop c N) :
    QuotSMulTop.equivQuotTensor c N (modRep α c g x) =
      (α g).baseChange (O ⧸ Ideal.span {c}) (QuotSMulTop.equivQuotTensor c N x) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact QuotSMulTop.equivQuotTensor_naturality_mk c (α g) x
end GlobalTheory.RedCharpoly
