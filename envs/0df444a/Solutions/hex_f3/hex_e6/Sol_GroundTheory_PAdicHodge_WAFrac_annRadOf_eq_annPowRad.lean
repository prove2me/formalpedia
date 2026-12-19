-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.annRadOf_eq_annPowRad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:08:13.366857+00:00
-- url     : https://prove2.me/submissions/2362d96f-1674-4213-8f2a-f186714cf763

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_77.hex_9c.Thm_GroundTheory_PAdicHodge_TeichLift_coe_annRadOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_annRadOf



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
variable {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
variable {ρ1 : Set.Ioo (0 : ℝ) 1} {σ1 : Set.Ioc (0 : ℝ) ρ1}
  (h : (ρ1 : ℝ) ≤ (frob ℂ_[p] p).powRadius ρ0) (hs : (((frob ℂ_[p] p).powRad σ0 :
    Set.Ioc (0 : ℝ) ((frob ℂ_[p] p).powRadius ρ0)) : ℝ) ≤ σ1)
  (hσ : (p : ℝ)⁻¹ ≤ σ0) (hσ1 : (p : ℝ)⁻¹ ≤ σ1)
omit hσ hσ1
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution (r : AnnRad ρ1 σ1) :
    annRadOf h hs r = (frob ℂ_[p] p).annPowRad (⟨(r : ℝ) ^ ((p : ℝ)⁻¹), rad_rpow_mem h hs r⟩ : AnnRad ρ0 σ0) := by
  apply Subtype.ext
  rw [coe_annRadOf, TeichLift.TeichFrob.coe_annPowRad, frob_a, pow_one]
  exact (Real.rpow_inv_natCast_pow (σ1.2.1.trans_le r.2.1).le hp.out.ne_zero).symm
end GroundTheory.PAdicHodge.WAFrac
