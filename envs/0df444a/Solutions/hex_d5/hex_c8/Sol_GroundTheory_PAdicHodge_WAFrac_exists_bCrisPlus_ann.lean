-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.exists_bCrisPlus_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:16:10.774792+00:00
-- url     : https://prove2.me/submissions/986dee30-195a-40f9-be89-6f5919ff0cbe

import Mathlib
import Definitions.hex_a3.hex_9b.Def_GroundTheory_PAdicHodge_WAFracBridge
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Definitions.hex_34.hex_72.Def_GroundTheory_PAdicHodge_WAFracNorm
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
import Definitions.hex_d8.hex_c9.Def_GroundTheory_PAdicHodge_WAFracLemmaO
import Theorems.hex_20.hex_e1.Thm_GroundTheory_PAdicHodge_WAFrac_radA_le_inv_p
import Theorems.hex_98.hex_65.Thm_GroundTheory_PAdicHodge_WAFrac_bcrisToAnn_pInv_mul
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_08.hex_83.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_pow
import Theorems.hex_d1.hex_85.Thm_GroundTheory_PAdicHodge_TeichLift_HasSum_res
import Theorems.hex_c2.hex_5b.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_mul
import Theorems.hex_df.hex_fa.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_nonneg
import Theorems.hex_51.hex_5c.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_pow
import Theorems.hex_23.hex_a5.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_toAnn
import Theorems.hex_20.hex_18.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_res
import Theorems.hex_fd.hex_08.Thm_GroundTheory_PAdicHodge_TeichLift_res_res
import Theorems.hex_b8.hex_e7.Thm_GroundTheory_PAdicHodge_WABridge_exists_bCrisPlus_approx_single
import Theorems.hex_52.hex_0a.Thm_GroundTheory_PAdicHodge_WABridge_radA_pos
import Theorems.hex_8b.hex_ab.Thm_GroundTheory_PAdicHodge_WAFrac_annNorm_awayToAnn_natCast_p
import Theorems.hex_4c.hex_12.Thm_GroundTheory_PAdicHodge_WAFrac_awayToAnn_eq_toAnn
import Theorems.hex_66.hex_9c.Thm_GroundTheory_PAdicHodge_WAFrac_bcrisToAnn_algebraMap
import Theorems.hex_30.hex_a3.Thm_GroundTheory_PAdicHodge_WAFrac_eq_acrisToAnn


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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WABridge WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
set_option maxHeartbeats 3200000
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution (k : ℕ) (y : (𝓣).RobbaTilde)
    (hy : (frob ℂ_[p] p).tildeFrob y = (p : (𝓣).RobbaTilde) ^ (k + 1) * y) :
    (∀ ρ : Set.Ioo (0 : ℝ) 1, ∃ z : (𝓣).RobbaExt ρ, (𝓣).ofRad ρ z = y) ∧
    ∃ b : BCrisPlus ℂ_[p] p, phiPlus ℂ_[p] p b = (p : BCrisPlus ℂ_[p] p) ^ (k + 1) * b ∧
      (∀ (ρ : Set.Ioo (0 : ℝ) 1) (hρ : (p : ℝ)⁻¹ < ρ) (z : (𝓣).RobbaExt ρ),
        (𝓣).ofRad ρ z = y → iotaPlus ℂ_[p] p b = iota p hρ z) ∧
      ∀ (ρ0 : Set.Ioo (0 : ℝ) 1) (σ0 : Set.Ioc (0 : ℝ) ρ0) (hσ : (p : ℝ)⁻¹ ≤ σ0)
        (_ : (ρ0 : ℝ) ≤ radTwo p) (ρ' : Set.Ioo (0 : ℝ) 1) (hρ' : (ρ0 : ℝ) ≤ ρ') (z : (𝓣).RobbaExt ρ'),
        (𝓣).ofRad ρ' z = y → bcrisToAnn hσ b = (𝓣).toAnn ρ0 σ0 ((𝓣).res hρ' z) := by
  obtain ⟨hext, b, j₀, s, c, t, hι, hφ, ht, hc, hb, happ⟩ := exists_bCrisPlus_approx_single k y hy
  refine ⟨hext, b, hφ, hι, fun ρ0 σ0 hσ h0 ρ' hρ' z hz => ?_⟩
  obtain ⟨z₂, hz₂⟩ := hext (radTwo p)
  have hres : (𝓣).res hρ' z = (𝓣).res h0 z₂ :=
    (𝓣).ofRad_injective ρ0 (by rw [(𝓣).ofRad_res, (𝓣).ofRad_res, hz, hz₂])
  set Z : (𝓣).Ann ρ0 σ0 := (𝓣).toAnn ρ0 σ0 ((𝓣).res hρ' z) with hZ

  have hcZ : (p : (𝓣).Ann ρ0 σ0) ^ j₀ * Z = acrisToAnn hσ c := by
    refine eq_acrisToAnn hσ fun N => ⟨t N, ?_, fun r => ?_⟩
    · obtain ⟨d, hd⟩ := hc N
      rw [hd]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · rw [ht N, map_mul, map_pow, map_natCast, ← mul_sub, (𝓣).annNorm_mul, (𝓣).annNorm_pow,
        annNorm_awayToAnn_natCast_p]
      have hr0 : (0 : ℝ) ≤ r := (rad_pos' r).le
      have hr1 : (r : ℝ) ^ j₀ ≤ 1 := pow_le_one₀ hr0 (rad_lt_one' r).le
      refine (mul_le_of_le_one_left ((𝓣).annNorm_nonneg _ _) hr1).trans ?_
      rw [hZ, awayToAnn_eq_toAnn, ← map_sub, (𝓣).annNorm_toAnn, hres]
      have hrT : (r : ℝ) ≤ radTwo p := r.2.2.trans h0
      have hrA : radA p ≤ (r : ℝ) := radA_le_inv_p.trans (hσ.trans r.2.1)
      have e1 : (𝓣).res h0 z₂ - awayToExt p ρ0 (s N) =
          (𝓣).res h0 ((𝓣).res (le_refl _) z₂ - awayToExt p (radTwo p) (s N)) := by
        rw [map_sub, (𝓣).res_res, res_awayToExt]
      rw [e1, (𝓣).extNorm_res]
      refine (happ N (radTwo p) le_rfl z₂ hz₂ ⟨r, (rad_pos' r), hrT⟩ hrA).trans ?_
      exact pow_le_pow_left₀ (radA_pos (p := p)).le (radA_le_inv_p.trans (hσ.trans σ0.2.2)) N
  rw [hb, map_mul, map_pow, bcrisToAnn_algebraMap, ← hcZ]
  calc (p : (𝓣).Ann ρ0 σ0) ^ j₀ * Z * bcrisToAnn hσ (pInv p) ^ j₀
      = Z * (bcrisToAnn hσ (pInv p) * (p : (𝓣).Ann ρ0 σ0)) ^ j₀ := by ring
    _ = Z := by rw [bcrisToAnn_pInv_mul, one_pow, mul_one]
end GroundTheory.PAdicHodge.WAFrac
