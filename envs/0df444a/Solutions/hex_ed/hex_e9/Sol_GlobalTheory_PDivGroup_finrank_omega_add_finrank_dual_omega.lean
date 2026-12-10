-- Prove2me | solution 1 for GlobalTheory.PDivGroup.finrank_omega_add_finrank_dual_omega
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T10:18:04.489853+00:00
-- url     : https://prove2.me/submissions/b375a63c-581c-48b4-af8b-16ade7ca1307

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_61.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneRanksFieldCharP
import Theorems.hex_49.hex_53.Thm_GlobalTheory_PDivGroup_finrank_rigExt
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_33.hex_31.Thm_GlobalTheory_PDivGroup_exact_rigOfOmega_rigToLie
import Theorems.hex_04.hex_0e.Thm_GlobalTheory_PDivGroup_rigOfOmega_injective_of_eq_zero
import Theorems.hex_30.hex_bc.Thm_GlobalTheory_PDivGroup_rigToLie_surjective
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [hp : Fact p.Prime]
variable (hW : Published.BarsottiTateDieudonne.WittModule) {K : Type} [Field K] (h : (p : K) = 0)
include hW h
namespace GlobalTheory.PDivGroup
theorem _root_.solution (G : PDivGroup p K) :
    Module.finrank K G.omega + Module.finrank K G.dual.omega = G.height := by
  obtain ⟨_, h1⟩ := finrank_rigExt hW h G
  have e := (G.rigToLie h).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (G.rigToLie_surjective h), finrank_top,
    LinearMap.exact_iff.1 (G.exact_rigOfOmega_rigToLie h),
    LinearMap.finrank_range_of_inj (G.rigOfOmega_injective_of_eq_zero h), h1] at e
  rw [← e, add_comm, ← Subspace.dual_finrank_eq]
end GlobalTheory.PDivGroup
