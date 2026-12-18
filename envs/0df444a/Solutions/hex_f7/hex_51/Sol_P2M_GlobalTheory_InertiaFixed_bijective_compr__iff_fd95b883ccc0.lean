-- Prove2me | solution 1 for P2M_GlobalTheory_InertiaFixed_bijective_compr__iff_fd95b883ccc0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T12:23:52.187708+00:00
-- url     : https://prove2.me/submissions/afeca95a-e1f5-4b2c-b121-4dbc4e6b3f23

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_84.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnramifiedH1CardInvariantsStatement
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_79.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardKerMulCardEq
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductFixedSubmoduleRestrictDual
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_25.hex_09.Thm_GlobalTheory_InfAdeleCM_bijective
import Theorems.hex_44.hex_3d.Thm_GlobalTheory_IsSymplecticBasis_bijective
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InertiaFixed
open ReciprocityTheory.Gal
namespace GlobalTheory.InertiaFixed
theorem _root_.solution {R A B C : Type} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] (b : A →ₗ[R] B →ₗ[R] C)
    (j : C ≃ₗ[R] R) : Function.Bijective (b.compr₂ j.toLinearMap) ↔ Function.Bijective b :=
  (LinearEquiv.congrRight (M := B) j).bijective.of_comp_iff' b
end GlobalTheory.InertiaFixed
