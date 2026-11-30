-- Prove2me | solution 1 for GroundTheory.PAdicHodge.gal_smul_mem_fil_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:36:59.954266+00:00
-- url     : https://prove2.me/submissions/01ace0cc-95f8-489a-b602-2f82dfce695e

import Mathlib
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_9c.hex_11.Def_GroundTheory_PAdicHodge_BdRField
import Theorems.hex_e7.hex_ce.Thm_GroundTheory_PAdicHodge_gal_smul_mem_fil

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Ideal WittVector IsLocalRing
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime] {L : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge
theorem _root_.solution (σ : Gal(PadicAlgCl p/L)) (i : ℤ) (x : 𝔹dR) :
    σ • x ∈ IsPerfectoidField.fil ℂ_[p] p i ↔ x ∈ IsPerfectoidField.fil ℂ_[p] p i := by
  refine ⟨fun h => ?_, gal_smul_mem_fil σ⟩
  have := gal_smul_mem_fil σ⁻¹ h
  rwa [inv_smul_smul] at this
end GroundTheory.PAdicHodge
