-- Prove2me | solution 1 for GroundTheory.Global.IdeleGroup.map_idealLevel_le_ker_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T00:44:52.866599+00:00
-- url     : https://prove2.me/submissions/3aa0efc8-14fa-489d-ab94-47c39a4bd02b

import Mathlib
import Definitions.hex_d1.hex_29.Def_GroundTheory_GlobalFields_TateThesis_Conductor
import Definitions.hex_58.hex_a9.Def_GroundTheory_GlobalFields_TateThesis_ConductorIdeal
import Theorems.hex_3f.hex_c6.Thm_GroundTheory_Global_IdeleGroup_idealLevel_le_ker_iff
import Theorems.hex_98.hex_aa.Thm_GroundTheory_Global_IdeleGroup_continuous_ofFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Topology Filter NumberField IsDedekindDomain Function
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Global
noncomputable section
open GroundTheory.Global.IdeleGroup
variable {K : Type*} [Field K] [NumberField K] {H : Type*} [Group H] [TopologicalSpace H]
namespace GroundTheory.Global.IdeleGroup
theorem _root_.solution (hH : NoSmallSubgroups H) (χ : IdeleGroup K →* H)
    (hχ : Continuous χ) {𝔪 : Ideal (𝓞 K)} (h𝔪 : 𝔪 ≠ ⊥) :
    (idealLevel 𝔪).map ofFinite ≤ χ.ker ↔ conductor (χ.comp ofFinite) ∣ 𝔪 := by
  rw [Subgroup.map_le_iff_le_comap, MonoidHom.comap_ker]
  exact idealLevel_le_ker_iff hH _ (hχ.comp continuous_ofFinite) h𝔪
end GroundTheory.Global.IdeleGroup
