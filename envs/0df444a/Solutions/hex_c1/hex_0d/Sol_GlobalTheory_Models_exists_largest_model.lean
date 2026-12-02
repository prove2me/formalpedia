-- Prove2me | solution 1 for GlobalTheory.Models.exists_largest_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:42:48.727931+00:00
-- url     : https://prove2.me/submissions/9428ec27-5733-4207-957f-92870b8420ec

import Mathlib
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_18.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelSupStatement
import Definitions.hex_05.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelObjAndAbcStatement
import Definitions.hex_dd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaLatticeFamiliesShiftInclusionStatement
import Definitions.hex_21.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLargestModel
import Theorems.hex_75.hex_94.Thm_GlobalTheory_Models_exists_greatest_of_sup_closed
import Theorems.hex_93.hex_d9.Thm_GlobalTheory_PhiGam_IsLat_shift
import Theorems.hex_d7.hex_ff.Thm_GlobalTheory_PhiGam_sh_le_sh
import Theorems.hex_8c.hex_ab.Thm_GlobalTheory_PhiGam_sh_sh_eq
import Theorems.hex_2e.hex_37.Thm_GlobalTheory_PhiGam_sh_zero_eq
import Theorems.hex_5d.hex_11.Thm_GlobalTheory_T_model_sup_alt
import Theorems.hex_0c.hex_be.Thm_GlobalTheory_T_obj_and_abc_of_model
import Theorems.hex_6a.hex_9a.Thm_GlobalTheory_T_phiGamma_lattice_families_shift_inclusion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.Models
namespace GlobalTheory.Models
theorem _root_.solution : ∀ {k G : Type} [Field k] [Group G] {l n : ℕ} [Fact l.Prime] [CharP k l] [NeZero n] {R : RingPG k l} (F : DFun R n G) {r : ℕ} {Dt : TopData n r} (M : ModTh F Dt) (A : Ob k G) (N₀ : Lats k n A.m), M.Model A N₀ → ∃ N, M.Model A N ∧ ∀ N', M.Model A N' → ∀ i, N' i ≤ N i := by
  intro k G _ _ l n _ _ _ R F r Dt M A N₀ h₀
  obtain ⟨-, hl₀, hab₀, -⟩ := GlobalTheory.T.obj_and_abc_of_model F M A N₀ h₀
  refine exists_greatest_of_sup_closed (fun N => M.Model A N)
    (fun i => sh (-(sg l Dt.h i : ℤ)) (N₀ i)) N₀ h₀ (fun i => ((hl₀ i).shift _).1) (fun N hN i => ?_)
    (fun N N' => GlobalTheory.T.model_sup_alt F M A N N')
  obtain ⟨-, hl, hab, -⟩ := GlobalTheory.T.obj_and_abc_of_model F M A N hN
  have h := sh_le_sh (-(sg l Dt.h i : ℤ)) (GlobalTheory.T.phiGamma_lattice_families_shift_inclusion (F.D A) Dt.h Dt.w N N₀ hl hl₀ hab hab₀ i)
  rwa [sh_sh_eq, neg_add_cancel, sh_zero_eq] at h
end GlobalTheory.Models
