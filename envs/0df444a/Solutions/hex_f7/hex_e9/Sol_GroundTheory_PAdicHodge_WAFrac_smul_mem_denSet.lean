-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.smul_mem_denSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:18:20.207402+00:00
-- url     : https://prove2.me/submissions/9c1763ff-3a1b-4ead-be75-6cd7ffabfeb4

import Mathlib
import Definitions.hex_fe.hex_f4.Def_GroundTheory_PAdicHodge_WAFracFinal
import Definitions.hex_08.hex_0b.Def_GroundTheory_PAdicHodge_ExistsFactorAnn
import Definitions.hex_68.hex_09.Def_GroundTheory_PAdicHodge_WAFracMain
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_f6.hex_94.Thm_GroundTheory_PAdicHodge_WAFrac_galois_mem_den
import Theorems.hex_2a.hex_d5.Thm_GroundTheory_PAdicHodge_WAFrac_isDomain_bCrisPlus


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
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WABridge WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {a b : BCrisPlus ℂ_[p] p}
  (hrel : ∀ σ : Gal(PadicAlgCl p/K), σ • a * b - a * σ • b =
    algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) (kummerC hε hζ σ : ℚ_[p]) * periodTPlus hε * σ • b * b)
include hrel
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution (hb : b ≠ 0) (σ : Gal(PadicAlgCl p/K)) {β : BCrisPlus ℂ_[p] p}
    (hβ : β ∈ denSet a b) : σ • β ∈ denSet a b := by
  have := isDomain_bCrisPlus (p := p)
  obtain ⟨γ, hγ⟩ := hβ
  have hσb : σ • b ≠ 0 := fun h => hb (MulAction.injective σ (show σ • b = σ • (0 : BCrisPlus ℂ_[p] p) by
    rw [h, smul_zero]))
  exact ⟨_, galois_mem_den (MulSemiringAction.toRingHom _ _ σ) hσb (hrel σ) hγ⟩
end GroundTheory.PAdicHodge.WAFrac
