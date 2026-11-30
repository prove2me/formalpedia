-- Prove2me | solution 1 for PI.SchurPlaces.LeviLA.Uw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:34:44.727113+00:00
-- url     : https://prove2.me/submissions/4f49c95e-81cb-4237-897c-2ae46d0fefb3

import Mathlib
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianCombinationZ
import Theorems.hex_97.hex_2b.Thm_P2M_PI_SchurPlaces_LeviLA_hJ_sub_left__70436fc14ab2
import Theorems.hex_d5.hex_1b.Thm_PI_SchurPlaces_LeviLA_spanLt_top
import Theorems.hex_8c.hex_00.Thm_PI_SchurPlaces_LeviLA_e_mem
import Theorems.hex_aa.hex_60.Thm_PI_SchurPlaces_LeviLA_hJ_X_left
import Theorems.hex_9b.hex_11.Thm_PI_SchurPlaces_LeviLA_perp_e
import Theorems.hex_90.hex_29.Thm_PI_SchurPlaces_LeviLA_hJ_U
import Theorems.hex_1e.hex_c7.Thm_PI_SchurPlaces_LeviLA_U_X_surj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexConjugate
open PI PI.SchurPlaces PI.SchurPlaces.LeviLA
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
variable {r k : ℕ}
variable {ε} {e f : Fin r → Fin n → ℂ} {z : Fin n → ℂ} {w : Fin k → Fin n → ℂ}
variable (U : (Matrix (Fin n) (Fin n) ℂ)ˣ)
variable {U}
namespace PI.SchurPlaces.LeviLA
theorem _root_.solution (H : Frame ε e f z w) (hU : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * Formalism.REAL.Jm ε * U = Formalism.REAL.Jm ε)
    (hS : InS e z (U : Matrix (Fin n) (Fin n) ℂ)) (b : Fin k) :
    (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ w b - uu (ε := ε) U w b ∈ Xs e := by
  have hUe : ∀ a, hJ ε (e a) ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ w b) = 0 := by
    intro a
    obtain ⟨x', hx', hxe⟩ := U_X_surj U hS (e_mem e a)
    rw [← hxe, hJ_U U hU]
    exact hJ_X_left hx' (fun c => H.ew c b)
  have hUz : hJ ε z ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ w b) = 0 := by
    have h0 : ((U : Matrix (Fin n) (Fin n) ℂ) - 1) *ᵥ z ∈ Xs e := by
      rw [← spanLt_top]; exact hS.2
    obtain ⟨x1, hx1, hx1e⟩ := U_X_surj U hS h0
    have e1 : z = (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ (z - x1) := by
      rw [Matrix.mulVec_sub, hx1e, Matrix.sub_mulVec, Matrix.one_mulVec, sub_sub_cancel]
    rw [e1, hJ_U U hU, hJ_sub_left', H.zw, hJ_X_left hx1 (fun c => H.ew c b), sub_zero]
  have := perp_e H _ hUe
  rw [hUz, zero_div, zero_smul, sub_zero] at this
  unfold uu Mm
  exact this
end PI.SchurPlaces.LeviLA
