-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.false_of_mul_eq_tTilde_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T01:23:54.092048+00:00
-- url     : https://prove2.me/submissions/31bfb3e7-5342-4bb5-88f9-2089c9217e7f

import Mathlib
import Definitions.hex_d8.hex_c9.Def_GroundTheory_PAdicHodge_WAFracLemmaO
import Definitions.hex_f6.hex_6a.Def_GroundTheory_PAdicHodge_WAFracHelp
import Definitions.hex_1d.hex_75.Def_GroundTheory_PAdicHodge_WAFracAlg
import Definitions.hex_ee.hex_6b.Def_GroundTheory_PAdicHodge_WAKummer
import Definitions.hex_fe.hex_f4.Def_GroundTheory_PAdicHodge_WAFracFinal
import Theorems.hex_90.hex_4a.Thm_GroundTheory_PAdicHodge_WAFrac_exists_bCris_of_mul_eq
import Theorems.hex_85.hex_8f.Thm_GroundTheory_PAdicHodge_ACris_not_forall_galB_sub_eq_kummerC
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_08.hex_83.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_pow
import Theorems.hex_c9.hex_e6.Thm_GroundTheory_PAdicHodge_TeichLift_res_self
import Theorems.hex_61.hex_7c.Thm_GroundTheory_PAdicHodge_WAFrac_annNorm_frobCirc_sub_eq_zero
import Theorems.hex_a8.hex_0a.Thm_GroundTheory_PAdicHodge_WAFrac_bcrisToAnn_injective
import Theorems.hex_fa.hex_27.Thm_GroundTheory_PAdicHodge_WAFrac_bcrisToAnn_periodTPlus
import Theorems.hex_d5.hex_c8.Thm_GroundTheory_PAdicHodge_WAFrac_exists_bCrisPlus_ann
import Theorems.hex_20.hex_56.Thm_GroundTheory_PAdicHodge_WAFrac_exists_eigen_of_ann
import Theorems.hex_2a.hex_d5.Thm_GroundTheory_PAdicHodge_WAFrac_isDomain_bCrisPlus
import Theorems.hex_05.hex_29.Thm_GroundTheory_PAdicHodge_WAPeriodT_ofRad_tTildeExt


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
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WABridge WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
  {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable (ρ1 : Set.Ioo (0 : ℝ) 1) (hσ : (p : ℝ)⁻¹ ≤ ((inRad p ρ1 : Set.Ioc (0 : ℝ) ρ1) : ℝ))
  (h1 : (ρ1 : ℝ) ≤ radTwo p)
set_option maxHeartbeats 3200000
include hε hζ h1
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution [FiniteDimensional ℚ_[p] K] {a b : BCrisPlus ℂ_[p] p} (hb : b ≠ 0)
    (hφ : phiPlus ℂ_[p] p a * b = (p : BCrisPlus ℂ_[p] p) * a * phiPlus ℂ_[p] p b)
    (hrel : ∀ σ : Gal(PadicAlgCl p/K), σ • a * b - a * σ • b =
      algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) (kummerC hε hζ σ : ℚ_[p]) * periodTPlus hε * σ • b * b)
    {m : ℕ} {Y : (𝓣).Ann ρ1 (inRad p ρ1)}
    (hY : Y * bcrisToAnn hσ b = (𝓣).toAnn ρ1 (inRad p ρ1) (tTildeExt p ε ρ1) ^ m * bcrisToAnn hσ a) :
    False := by
  have := isDomain_bCrisPlus (p := p)

  have h3 := annNorm_frobCirc_sub_eq_zero ρ1 hσ hε hζ hb hφ hY

  obtain ⟨g, hg, hgY⟩ := exists_eigen_of_ann ρ1 (m + 1) Y h3
  have hY' : (𝔽).tildeFrob ((𝓣).ofRad ρ1 g) = (p : (𝓣).RobbaTilde) ^ (m + 1) * (𝓣).ofRad ρ1 g := by
    rw [TeichLift.TeichFrob.tildeFrob_ofRad, hg, map_mul, map_pow, map_natCast, (𝓣).ofRad_res]

  obtain ⟨-, β, -, -, hann⟩ := exists_bCrisPlus_ann m _ hY'
  have hβ : bcrisToAnn hσ β = Y := by
    rw [hann ρ1 (inRad p ρ1) hσ h1 ρ1 le_rfl g rfl, (𝓣).res_self, hgY]
  have ht := bcrisToAnn_periodTPlus hε hζ hσ h1 (le_refl (ρ1 : ℝ)) (tTildeExt p ε ρ1)
    (ofRad_tTildeExt hε hζ ρ1)
  rw [(𝓣).res_self] at ht
  have hβb : β * b = periodTPlus hε ^ m * a := by
    apply bcrisToAnn_injective hσ
    rw [map_mul, map_mul, map_pow, hβ, hY, ht]
  obtain ⟨u, hu⟩ := exists_bCris_of_mul_eq hε hζ hb hβb _ hrel
  exact not_forall_galB_sub_eq_kummerC hε hζ u hu
end GroundTheory.PAdicHodge.WAFrac
