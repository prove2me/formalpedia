-- Prove2me | solution 1 for GlobalTheory.Sieg.Gal.rel_geomProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:57:50.318388+00:00
-- url     : https://prove2.me/submissions/1b4bd38c-656f-439c-8dae-ec9ee7e33c4b

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionHolomorphic
import Definitions.hex_77.hex_21.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasQExpansionModularForm
import Definitions.hex_28.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitCoeffGaloisLevel
import Theorems.hex_94.hex_b7.Thm_GlobalTheory_Sieg_Gal_q_ne
import Theorems.hex_17.hex_f3.Thm_GlobalTheory_Sieg_Gal_Cj_congr
import Theorems.hex_bf.hex_9d.Thm_GlobalTheory_Sieg_Gal_Cj_mul
import Theorems.hex_5e.hex_c4.Thm_GlobalTheory_Sieg_Gal_Cj_sub
import Theorems.hex_ba.hex_a2.Thm_GlobalTheory_Sieg_Gal_Cj_const
import Theorems.hex_dc.hex_c9.Thm_GlobalTheory_Sieg_Gal_Cj_rel
import Theorems.hex_00.hex_fe.Thm_GlobalTheory_Sieg_Gal_Rel_congr
import Theorems.hex_46.hex_06.Thm_GlobalTheory_Sieg_Gal_Rel_mul
import Theorems.hex_1c.hex_ef.Thm_GlobalTheory_Sieg_Gal_Rel_sub
import Theorems.hex_88.hex_69.Thm_GlobalTheory_Sieg_Gal_Rel_const
import Theorems.hex_36.hex_02.Thm_GlobalTheory_Sieg_Gal_Rel_one
import Theorems.hex_e6.hex_20.Thm_GlobalTheory_Sieg_Gal_Rel_qzpow
import Theorems.hex_65.hex_44.Thm_GlobalTheory_Sieg_Gal_cj_tprod
import Theorems.hex_15.hex_1e.Thm_GlobalTheory_Sieg_Gal_geomProd_shift
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_f8.hex_ab.Thm_GlobalTheory_HasQExpansion_const
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.Sieg.Model GlobalTheory.Sieg.Hol PowerSeries
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.Gal
local notation "𝕢" => Function.Periodic.qParam
variable {σ : ℂ ≃+* ℂ} {h : ℝ} {f f' g g' : ℍ → ℂ}
namespace GlobalTheory.Sieg.Gal
theorem _root_.solution (hh : 0 < h) {M : ℕ} (hM : 0 < M) (w : ℂ) (j : ℤ) :
    Rel σ h (fun τ => geomProd (𝕢 h τ ^ M) (𝕢 h τ ^ j * w)) fun τ => geomProd (𝕢 h τ ^ M) (𝕢 h τ ^ j * σ w) := by
  have key : ∀ (K : ℕ) (j : ℤ), 0 ≤ j + K →
      Rel σ h (fun τ => geomProd (𝕢 h τ ^ M) (𝕢 h τ ^ j * w)) fun τ => geomProd (𝕢 h τ ^ M) (𝕢 h τ ^ j * σ w) := by
    intro K
    induction K with
    | zero =>
      intro j hj
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j by simpa using hj)
      have := (cj_tprod (σ := σ) hh (e := fun m => M * (m + 1) + n) (fun m => by nlinarith) (-w)).rel
      refine this.congr (fun τ => ?_) fun τ => ?_
      · unfold geomProd; congr 1; funext m; rw [zpow_natCast]; ring
      · unfold geomProd; congr 1; funext m; rw [zpow_natCast, map_neg]; ring
    | succ K ih =>
      intro j hj
      have h1 := ih (j + M) (by push_cast at hj; omega)
      have h2 := (Rel.one.sub ((Rel.qzpow (σ := σ) hh (j + M)).mul (Rel.const w))).mul h1
      have hq : ∀ τ : ℍ, ‖𝕢 h τ ^ M‖ < 1 := fun τ => by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) (Function.Periodic.norm_qParam_lt_one hh τ.im_pos) hM.ne'
      have e : ∀ (τ : ℍ) (v : ℂ), 𝕢 h τ ^ M * (𝕢 h τ ^ j * v) = 𝕢 h τ ^ (j + M) * v := fun τ v => by
        rw [zpow_add₀ (q_ne h τ), zpow_natCast]; ring
      refine h2.congr (fun τ => ?_) fun τ => ?_
      · rw [geomProd_shift (hq τ), e]
      · rw [geomProd_shift (hq τ), e]
  exact key j.natAbs j (by omega)
end GlobalTheory.Sieg.Gal
