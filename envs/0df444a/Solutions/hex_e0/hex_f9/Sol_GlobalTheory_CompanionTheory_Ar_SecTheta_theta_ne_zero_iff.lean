-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SecTheta.theta_ne_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:06:20.614124+00:00
-- url     : https://prove2.me/submissions/2bc0bdbb-1bf4-4041-ad42-f39033374eb7

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_e6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_SectionsPowThetaFunctions
import Definitions.hex_5a.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsThetaBasisOfFactor
import Theorems.hex_21.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_exists_chart
import Theorems.hex_7e.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_frame_ne
import Theorems.hex_c8.hex_67.Thm_GlobalTheory_top_le_preimage_basicOpen_iff
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_top_le_preimage_iff_mem
import Theorems.hex_65.hex_fe.Thm_GlobalTheory_top_le_preimage_mono
import Theorems.hex_c8.hex_5f.Thm_P2M_GlobalTheory_top_le_preimage_of_valAt__ne_zero_a6acb076de42


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SecTheta
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ}
variable (u : HolUnif A L g)
variable {u}
namespace GlobalTheory.CompanionTheory.Ar.SecTheta
theorem _root_.solution (hL : L.IsLB) {N : ℕ} {s : LB.Sec (Out.powOver A L ⊤ N)}
    {Θ : (Fin g → ℂ) → ℂ}
    (hΘ : ∀ z j, ⊤ ≤ (lp (u.ex z)) ⁻¹ᵁ (Out.powOver A L ⊤ N).U j →
      Θ z = valAt' (lp (u.ex z)) ((Out.powOver A L ⊤ N).U j) (s.f j) / ∏ k, u.fr (j k) z)
    (z : Fin g → ℂ) : Θ z ≠ 0 ↔ ⊤ ≤ (lp (u.ex z)) ⁻¹ᵁ Out.nonzeroLocus s := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := exists_chart (L := L) hL N (u.ex z)
    rw [hΘ z j hj] at h
    have hv := left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at h)
    have hb := (GlobalTheory.top_le_preimage_basicOpen_iff _ _ _).2 hv
    exact GlobalTheory.top_le_preimage_mono _ (le_iSup (fun k => _ : _ → _) j) hb
  · intro h
    have hm := (GlobalTheory.top_le_preimage_iff_mem _ _).1 h
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 hm
    have hb := (GlobalTheory.top_le_preimage_iff_mem _ _).2 hk
    have hv := (GlobalTheory.top_le_preimage_basicOpen_iff _ _ _).1 hb
    have hj := GlobalTheory.top_le_preimage_of_valAt'_ne_zero _ hv
    rw [hΘ z k hj]
    exact div_ne_zero hv (frame_ne u z k hj)
end GlobalTheory.CompanionTheory.Ar.SecTheta
