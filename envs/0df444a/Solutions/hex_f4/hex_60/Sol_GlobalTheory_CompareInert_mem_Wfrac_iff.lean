-- Prove2me | solution 1 for GlobalTheory.CompareInert.mem_Wfrac_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:57:58.144136+00:00
-- url     : https://prove2.me/submissions/9682de86-c636-47f8-a442-fb9a240fa7da

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_60.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffRenameEquiv
import Definitions.hex_22.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralSubst
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
import Definitions.hex_d1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeOfLiesOver
import Definitions.hex_20.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DatumCurveIntegralUnitDiscModel
import Definitions.hex_cb.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralWOfMulEqOne
import Theorems.hex_49.hex_a5.Thm_GlobalTheory_CompareInert_mem_Wp_of_kur
import Theorems.hex_a9.hex_cb.Thm_GlobalTheory_CompareInert_Wp_subset_Wfrac
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_CompareInert_Wfrac_subset_Kur
import Theorems.hex_fe.hex_91.Thm_GlobalTheory_CompareInert_norm_l_lt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Classical
open GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.CompareInert
open Formalism.MainNotions.GL3Theta
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompareInert
theorem _root_.solution {x : ℂ_[l]} : x ∈ product_zeroth_first_parts.Wfrac l ↔ InWf x := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := exists_pow_norm_le (norm_l_lt) x
    exact ⟨k, mem_Wp_of_kur (mul_mem (pow_mem (natCast_mem _ l) k) (Wfrac_subset_Kur h)) hk⟩
  · rintro ⟨k, hk⟩
    have hc : (l : ℂ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
    have h1 := Wp_subset_Wfrac hk
    have h2 : x = algebraMap ℚ_[l] ℂ_[l] (((l : ℚ_[l]) ^ k)⁻¹) * ((l : ℂ_[l]) ^ k * x) := by
      rw [map_inv₀, map_pow, map_natCast]
      field_simp
    rw [h2]
    exact mul_mem (Subalgebra.algebraMap_mem _ _) h1
end GlobalTheory.CompareInert
