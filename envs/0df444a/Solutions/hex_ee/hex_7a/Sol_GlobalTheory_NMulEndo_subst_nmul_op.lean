-- Prove2me | solution 1 for GlobalTheory.NMulEndo.subst_nmul_op
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:58:58.748856+00:00
-- url     : https://prove2.me/submissions/85f761e2-87fa-46ee-8b70-3670aa6b46e2

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_39.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffNmul
import Definitions.hex_5d.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomNmulOfIsLaw
import Theorems.hex_85.hex_32.Thm_GlobalTheory_NMulEndo_constantCoeff_op
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_NMulEndo_op_interchange
import Theorems.hex_61.hex_71.Thm_GlobalTheory_NMulEndo_op_zero_zero
import Theorems.hex_46.hex_88.Thm_GlobalTheory_NMulEndo_subst_nmul_zero
import Theorems.hex_41.hex_f2.Thm_GlobalTheory_NMulEndo_subst_nmul_succ
import Theorems.hex_53.hex_15.Thm_GlobalTheory_NMulEndo_constantCoeff_subst_nmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NMulEndo
variable {R : Type} [CommRing R] {d : ℕ}
namespace GlobalTheory.NMulEndo
theorem _root_.solution {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R} (hμ : IsLaw μ) (k : ℕ)
    {τ : Type} {a b : Fin d → MvPowerSeries τ R} (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) :
    (fun j => subst (op μ a b) (nmul μ k j)) =
      op μ (fun j => subst a (nmul μ k j)) (fun j => subst b (nmul μ k j)) := by
  have hab := constantCoeff_op μ hμ.const ha hb
  induction k with
  | zero =>
    rw [subst_nmul_zero μ hab, subst_nmul_zero μ ha, subst_nmul_zero μ hb, op_zero_zero hμ]
  | succ k ih =>
    rw [subst_nmul_succ μ hμ.const hab, ih, subst_nmul_succ μ hμ.const ha,
      subst_nmul_succ μ hμ.const hb,
      op_interchange hμ (constantCoeff_subst_nmul μ hμ.const ha k)
        (constantCoeff_subst_nmul μ hμ.const hb k) ha hb]
end GlobalTheory.NMulEndo
