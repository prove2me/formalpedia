-- Prove2me | solution 1 for GlobalTheory.HilbertNinety.tw_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:48:43.360719+00:00
-- url     : https://prove2.me/submissions/04eec35e-91b6-4a27-a5c8-9c6e0e9b81b4

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_03.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLinearEquivOfPiFinPowFiniteStatement
import Definitions.hex_6a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisDescentSemilinearBijectiveStatement
import Definitions.hex_df.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoboundaryOfNormOneInSubalgebra
import Theorems.hex_29.hex_2a.Thm_GlobalTheory_HilbertNinety_mapS_pow_succ
import Theorems.hex_39.hex_ed.Thm_GlobalTheory_HilbertNinety_coe_galAct
import Theorems.hex_12.hex_86.Thm_GlobalTheory_HilbertNinety_nrmG_succ
import Theorems.hex_17.hex_b2.Thm_GlobalTheory_HilbertNinety_tw_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.HilbertNinety
variable {F F' : Type} [Field F] [Field F'] [Algebra F F']
namespace GlobalTheory.HilbertNinety
theorem _root_.solution (s : F' ≃ₐ[F] F') {n : ℕ} (B : Subalgebra F' (Matrix (Fin n) (Fin n) F'))
    (hB : ∀ x ∈ B, x.map s ∈ B) (δ : GL (Fin n) F')
    (hδ : ((δ⁻¹ : GL (Fin n) F') : Matrix (Fin n) (Fin n) F') ∈ B) (j : ℕ) (v : B) :
    (((tw s B hB δ hδ ^ j) v : B) : Matrix (Fin n) (Fin n) F') =
      (v : Matrix (Fin n) (Fin n) F').map ⇑(s ^ j) *
        (((nrmG (galAct F F' n) s j δ)⁻¹ : GL (Fin n) F') : Matrix (Fin n) (Fin n) F') := by
  induction j generalizing v with
  | zero =>
    ext i k
    simp [nrmG]
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply, ih, tw_apply, mapS_mul, ← mapS_pow_succ, nrmG_succ, mul_inv_rev,
      Units.val_mul, ← map_inv, coe_galAct, mul_assoc]
end GlobalTheory.HilbertNinety
