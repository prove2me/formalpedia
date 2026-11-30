-- Prove2me | solution 1 for GlobalTheory.T.sUnit_mem_kummerNorms_of_local_norms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:17:37.029079+00:00
-- url     : https://prove2.me/submissions/ea52c057-d6f3-47f3-b30b-f5cb6316b4d2

import Mathlib
import Definitions.hex_bd.hex_86.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitMemKummerNormsOfLocalNorms
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_83.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitMemKummerNormsOfLocalNormsStatement
import Theorems.hex_d0.hex_b9.Thm_GlobalTheory_CNorm_sUnit_mem_kNorm_of_mem_finNorm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) (F : Type) [Field F] [NumberField F] [IsTotallyComplex F] (ζ : F) (δ : Fˣ) (S : Finset (HeightOneSpectrum (𝓞 F))), p.Prime → IsPrimitiveRoot ζ p → AdmP p F S → δ ∈ sUnits F S → (∀ r : F, r ^ p ≠ (δ : F)) → ∀ x ∈ sUnits F S, x ∈ finNorm p F δ S → x ∈ kNorm p (RingHom.id F) (δ : F) := by
  first | exact @GlobalTheory.CNorm.sUnit_mem_kNorm_of_mem_finNorm | exact GlobalTheory.CNorm.sUnit_mem_kNorm_of_mem_finNorm | (intros; apply GlobalTheory.CNorm.sUnit_mem_kNorm_of_mem_finNorm <;> assumption)
end _root_.GlobalTheory.T
