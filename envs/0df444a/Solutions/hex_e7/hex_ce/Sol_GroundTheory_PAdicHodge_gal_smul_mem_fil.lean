-- Prove2me | solution 1 for GroundTheory.PAdicHodge.gal_smul_mem_fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:24:50.573973+00:00
-- url     : https://prove2.me/submissions/fa569078-309a-453b-918e-31cc98292a93

import Mathlib
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_9c.hex_11.Def_GroundTheory_PAdicHodge_BdRField
import Theorems.hex_07.hex_cb.Thm_GroundTheory_PAdicHodge_gal_smul_bDeRham_def
import Theorems.hex_2d.hex_60.Thm_GroundTheory_PAdicHodge_maximalIdeal_eq_span_gal_smul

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
theorem _root_.solution (σ : Gal(PadicAlgCl p/L)) {i : ℤ} {x : 𝔹dR}
    (hx : x ∈ IsPerfectoidField.fil ℂ_[p] p i) : σ • x ∈ IsPerfectoidField.fil ℂ_[p] p i := by
  have hϖ := IsPerfectoidField.maximalIdeal_eq_span_varpi ℂ_[p] p
  obtain ⟨b, rfl⟩ := (IsPerfectoidField.mem_fil_iff hϖ).1 hx
  refine (IsPerfectoidField.mem_fil_iff (maximalIdeal_eq_span_gal_smul σ hϖ)).2 ⟨σ • b, ?_⟩
  rw [gal_smul_bDeRham_def, map_mul, map_zpow₀, galBdRField_algebraMap, galBdRField_algebraMap]
end GroundTheory.PAdicHodge
