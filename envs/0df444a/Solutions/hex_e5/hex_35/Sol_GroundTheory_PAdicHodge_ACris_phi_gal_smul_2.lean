-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.phi_gal_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:26:21.507097+00:00
-- url     : https://prove2.me/submissions/fc7957f8-9b30-41e4-8357-54dcae1e2abb

import Mathlib
import Definitions.hex_9f.hex_e1.Def_GroundTheory_PAdicHodge_FactorizationFactorialLe
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Theorems.hex_89.hex_74.Thm_GroundTheory_PAdicHodge_ACris_phi_eq_extendEndo
import Theorems.hex_6e.hex_5b.Thm_GroundTheory_PAdicHodge_ACris_phiZero_gal_smul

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
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "θ" => WittVector.fontaineTheta (normInteger ℂ_[p]) p
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger ℂ_[p]) p)
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) (x : ACris ℂ_[p] p) :
    phi ℂ_[p] p (σ • x) = σ • phi ℂ_[p] p x := by
  have h0 : (phiZero ℂ_[p] p).comp (galZero σ) = (galZero σ).comp (phiZero ℂ_[p] p) :=
    RingHom.ext fun y => phiZero_gal_smul σ y
  have h : (phi ℂ_[p] p).comp (galCris σ) = (galCris σ).comp (phi ℂ_[p] p) := by
    rw [phi_eq_extendEndo, galCris, extendEndo_comp, extendEndo_comp, h0]
  exact congrFun (congrArg DFunLike.coe h) x
end GroundTheory.PAdicHodge.ACris
