-- Prove2me | solution 1 for GlobalTheory.T.etaleCohomology_local_to_global_ringMap_indEtale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:22:39.02869+00:00
-- url     : https://prove2.me/submissions/a6de3d19-3417-4b50-8d42-e7f77fe5671c

import Mathlib
import Definitions.hex_b5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyLocalToGlobalRingMapIndEtale
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_1b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyLocalToGlobalRingMapIndEtaleStatement
import Theorems.hex_2a.hex_51.Thm_GlobalTheory_EtC_BcCoprod_main
import Theorems.hex_ef.hex_d1.Thm_GlobalTheory_EtC_Descent_main
import Theorems.hex_da.hex_a6.Thm_GlobalTheory_EtC_FreeCofan_main
import Theorems.hex_4d.hex_df.Thm_GlobalTheory_EtC_FreeHom_main
import Theorems.hex_ab.hex_0c.Thm_GlobalTheory_EtC_HCElements_main
import Theorems.hex_28.hex_48.Thm_GlobalTheory_EtC_HCEqv_main
import Theorems.hex_00.hex_ab.Thm_GlobalTheory_EtC_HCZero_main
import Theorems.hex_c0.hex_b9.Thm_GlobalTheory_EtC_HCofan_main
import Theorems.hex_df.hex_38.Thm_GlobalTheory_EtC_LocGlobSp_main
import Theorems.hex_13.hex_7b.Thm_GlobalTheory_EtC_RingContH_main
import Theorems.hex_31.hex_9e.Thm_GlobalTheory_EtC_RingCont_main
import Theorems.hex_a6.hex_85.Thm_GlobalTheory_LocGlobRing_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (F : Shv R), Finitary F → ∀ (A B C : Type) [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C] (φ : B →ₐ[A] C), (∀ (O : Type) [CommRing O] [Algebra A O], SH O → IndEt A O → Eqv R (spMap (Algebra.TensorProduct.map (AlgHom.id A O) φ).toRingHom) F) → Eqv R (spMap φ.toRingHom) F := by
  first | (exact @GlobalTheory.LocGlobRing.main) | (exact GlobalTheory.LocGlobRing.main) | (intros; apply GlobalTheory.LocGlobRing.main  <;> assumption)
end _root_.GlobalTheory.T
