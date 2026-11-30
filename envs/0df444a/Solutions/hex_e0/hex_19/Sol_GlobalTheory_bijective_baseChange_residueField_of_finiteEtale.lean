-- Prove2me | solution 1 for GlobalTheory.bijective_baseChange_residueField_of_finiteEtale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:57:11.517139+00:00
-- url     : https://prove2.me/submissions/4a95462c-ec6d-42c4-ae20-9bdaf2c493a0

import Mathlib
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_e5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveBaseChangeResidueFieldOfFiniteEtale
import Theorems.hex_06.hex_fb.Thm_GlobalTheory_bijective_baseChange_residueField_of_etale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (R A B : Type) [CommRing R] [HenselianLocalRing R] [CommRing A] [CommRing B] [Algebra R A]
      [Algebra R B] [Algebra.Etale R A] [Module.Finite R A] [Algebra.Etale R B]
      [Module.Finite R B],
      Function.Bijective (fun φ : A →ₐ[R] B =>
        Algebra.TensorProduct.map (AlgHom.id (ResidueField R) (ResidueField R)) φ) :=
  fun R A B _ _ _ _ _ _ _ _ _ _ => bijective_baseChange_residueField_of_etale R A B
end GlobalTheory
