-- Prove2me | solution 1 for P2M_GlobalTheory_LatStep_isIntB_add__35eeddbd294d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:53:49.295041+00:00
-- url     : https://prove2.me/submissions/e45a7dfe-0992-469b-bb91-5a4e07903bad

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_f4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderLatticeBasisIntegrality
import Definitions.hex_d0.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealIntegralLattice
import Definitions.hex_61.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicIntegralTensorBasisRingEventuallyStatement
import Definitions.hex_c7.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyOneTmulAdicIntegralCoordsStatement
import Definitions.hex_ee.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntSmulIsAdicIntegralInTensorBasisStatement
import Definitions.hex_63.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeftBasisCoordsAdicCompletionStatement
import Definitions.hex_6f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlmostAllPlacesBasisIntegral
import Definitions.hex_f3.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasisChangeAdicTensorIdentity
import Definitions.hex_d7.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisOverSubfieldEmbedding
import Definitions.hex_e5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSumTwoSidedMulEqMatrixUnitUnitaryDatumStatement
import Definitions.hex_6e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralConjOfIntegralConjGeneratorStatement
import Definitions.hex_8d.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralConjugatorsDifferByCentralizer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LatStep
namespace GlobalTheory.LatStep
theorem _root_.solution (v : HeightOneSpectrum ℤ) {M : Type} [AddCommGroup M] [Module ℚ M] {κ : Type}
    (b : Module.Basis κ ℚ M) {x y : v.adicCompletion ℚ ⊗[ℚ] M} (hx : IsIntB v b x) (hy : IsIntB v b y) :
    IsIntB v b (x + y) := fun i => by
  rw [map_add, Finsupp.add_apply]; exact add_mem (hx i) (hy i)
end GlobalTheory.LatStep
