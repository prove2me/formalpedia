-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.exists_fProd_gal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:19:13.565789+00:00
-- url     : https://prove2.me/submissions/eb232444-9444-4a79-8762-c4a3a429d28b

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Theorems.hex_bc.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_prod_dvd_of_g
import Theorems.hex_94.hex_75.Thm_GroundTheory_PAdicHodge_WAFrac_ptInf_g
import Theorems.hex_8a.hex_8b.Thm_GroundTheory_PAdicHodge_WAFrac_fInf_g
import Theorems.hex_40.hex_22.Thm_GroundTheory_PAdicHodge_WAFrac_normPtExt_eq_mul_of_assoc
import Theorems.hex_cb.hex_11.Thm_GroundTheory_PAdicHodge_WAFrac_extMap_fProd
import Theorems.hex_41.hex_f6.Thm_GroundTheory_PAdicHodge_WAFrac_exists_assoc_ptSeq
import Theorems.hex_1e.hex_f5.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_prod_ne_zero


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
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace WAEval WAPeriodT WABridge Filter
  Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) (P0 : (𝓣).Pt) (ρ0 : Set.Ioo (0 : ℝ) 1)
    (h : ∃ u : (𝓣).int, IsUnit u ∧ ((galIso σ).ψ P0.1 : WC p) = u * P0.1) :
    ∃ v v' : (𝓣).RobbaExt ρ0,
      (galIso σ).extMap ρ0 (fInf P0 ρ0).prod = (fInf P0 ρ0).prod * v ∧ v * v' = 1 := by
  rw [extMap_fProd]
  have h1 : (fInf P0 ρ0).prod ∣ (fInfGal σ P0 ρ0).prod := InfProd.prod_dvd_of_g _ _ fun n => by
    obtain ⟨u, hu, hue⟩ := exists_assoc_ptSeq σ P0 h n
    rw [fInf_g]
    show ∃ w w', _ = (ptInf _ _ _ _ _ ρ0).g n * w ∧ w * w' = 1
    rw [ptInf_g]
    exact normPtExt_eq_mul_of_assoc hu hue ρ0
  have h2 : (fInfGal σ P0 ρ0).prod ∣ (fInf P0 ρ0).prod := InfProd.prod_dvd_of_g _ _ fun n => by
    obtain ⟨u, hu, hue⟩ := exists_assoc_ptSeq σ P0 h n
    obtain ⟨v, huv⟩ := hu.exists_right_inv
    have hv : IsUnit v := IsUnit.of_mul_eq_one u (by rw [mul_comm]; exact huv)
    have huv' : (u : WC p) * (v : WC p) = 1 := by
      have h' : ((u * v : (𝓣).int) : WC p) = ((1 : (𝓣).int) : WC p) := by rw [huv]
      rwa [Subring.coe_mul, Subring.coe_one] at h'
    have hve : ((ptSeq P0 n).1 : WC p) = v * (galPt σ (ptSeq P0 n)).1 := by
      rw [hue, ← mul_assoc, mul_comm (v : WC p), huv', one_mul]
    show ∃ w w', (ptInf _ _ _ _ _ ρ0).g n = _ * w ∧ w * w' = 1
    rw [ptInf_g, fInf_g]
    exact normPtExt_eq_mul_of_assoc hv hve ρ0
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  refine ⟨a, b, ha, ?_⟩
  apply mul_left_cancel₀ (fInf P0 ρ0).prod_ne_zero
  rw [← mul_assoc, ← ha, ← hb, mul_one]
end GroundTheory.PAdicHodge.WAFrac
