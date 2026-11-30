-- Prove2me | solution 1 for GroundTheory.PAdicHodge.gal_smul_bdR_def
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T07:58:20.71979+00:00
-- url     : https://prove2.me/submissions/1662d34c-4a58-4fc0-9e3e-80fa96f74438

import Mathlib
import Definitions.hex_9a.hex_c1.Def_GroundTheory_PAdicHodge_ThetaPlus
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois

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
open Ideal WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝕎𝒪♭" => WittVector p (PreTilt (normInteger ℂ_[p]) p)
local notation "𝔸" => Localization.Away (p : WittVector p (PreTilt (normInteger ℂ_[p]) p))
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "J" => RingHom.ker (fontaineThetaInvertP (normInteger ℂ_[p]) p)
local notation "θ" => WittVector.fontaineTheta (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) (x : 𝔹) : σ • x = galBdRHom σ x := rfl
end GroundTheory.PAdicHodge
