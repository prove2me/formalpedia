-- Prove2me | solution 1 for GroundTheory.PAdicHodge.DMTeich.exists_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:06:32.844329+00:00
-- url     : https://prove2.me/submissions/ac625b19-3d85-41d2-9094-4b887a35b531

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Theorems.hex_8a.hex_5f.Thm_GroundTheory_PAdicHodge_DMTeich_matOp_smul_of_fix
import Theorems.hex_f7.hex_e0.Thm_GroundTheory_PAdicHodge_DMTeich_resOp_smul
import Theorems.hex_70.hex_57.Thm_GroundTheory_PAdicHodge_DMTeich_red_matOp
import Theorems.hex_e9.hex_aa.Thm_GroundTheory_PAdicHodge_DMTeich_red_iterate_matOp
import Theorems.hex_ee.hex_4a.Thm_GroundTheory_PAdicHodge_DMTeich_redV_sub
import Theorems.hex_15.hex_34.Thm_P2M_GroundTheory_PAdicHodge_DMTeich_redV__0_smul_778560f73053
import Theorems.hex_35.hex_2a.Thm_P2M_GroundTheory_PAdicHodge_DMTeich_exists_eq__0_smul_of_red_eedbcbb5434a
import Theorems.hex_fb.hex_d2.Thm_GroundTheory_PAdicHodge_DMTeich_exists_lift
import Theorems.hex_c0.hex_fe.Thm_GroundTheory_PAdicHodge_DMTeich_matOp_sub_surjective
import Theorems.hex_fb.hex_91.Thm_GroundTheory_PAdicHodge_SemilinearResidue_exists_fixed_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.DMTeich
open TeichLift Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
variable {F : T.TeichFrob} (U : FixedUnif F)
open FixedUnif
variable {U}
variable {ι : Type*}
variable [Fintype ι]
variable {e : ℕ}
variable [IsAlgClosed L]
variable (U)
namespace GroundTheory.PAdicHodge.DMTeich
theorem _root_.solution (he : 0 < e) (A : Matrix ι ι Γ) {τ : Γ →+* Γ}
    (hτ : ∀ y, T.red (τ y) = T.red y ^ p ^ e) (hτϖ : τ U.ϖ0 = U.ϖ0) (x₀ : ι → Γ)
    (hx₀ : ∀ N, redV T ((⇑(matOp A τ))^[N] x₀) ≠ 0) :
    ∃ y, matOp A τ y = y ∧ redV T y ≠ 0 := by
  obtain ⟨yb, hyb0, hyb⟩ := SemilinearResidue.exists_fixed_ne_zero (p := p) he
    (resOp_smul (T := T) (e := e) A) (redV T x₀)
    (fun N => by rw [← red_iterate_matOp A hτ]; exact hx₀ N)
  obtain ⟨y₀, rfl⟩ := exists_lift (T := T) yb
  obtain ⟨w, hw⟩ := exists_eq_ϖ0_smul_of_red U (matOp A τ y₀ - y₀) (by
    rw [redV_sub, red_matOp A hτ, hyb, sub_self])
  obtain ⟨x, hx⟩ := matOp_sub_surjective U he A hτ hτϖ w
  refine ⟨y₀ - U.ϖ0 • x, ?_, ?_⟩
  · rw [map_sub, matOp_smul_of_fix A hτϖ, sub_eq_sub_iff_sub_eq_sub, hw, ← smul_sub, hx]
  · rw [redV_sub, redV_ϖ0_smul, sub_zero]
    exact hyb0
end GroundTheory.PAdicHodge.DMTeich
