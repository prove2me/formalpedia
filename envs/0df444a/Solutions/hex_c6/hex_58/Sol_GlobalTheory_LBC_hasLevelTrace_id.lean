-- Prove2me | solution 1 for GlobalTheory.LBC.hasLevelTrace_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:09:15.569352+00:00
-- url     : https://prove2.me/submissions/09e1368d-2fbb-46bd-8d43-47b7371ab164

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_06.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsLevelProjLevelProj
import Theorems.hex_f0.hex_70.Thm_GlobalTheory_LBC_isLevelProj_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open scoped Topology
open GlobalTheory GlobalTheory.LBC
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.LBC
theorem _root_.solution (π : Representation ℂ G V) (K : Subgroup G) [FiniteDimensional ℂ (fixed π K)] :
    HasLevelTrace π K LinearMap.id (Module.finrank ℂ (fixed π K)) :=
  ⟨inferInstance, _, isLevelProj_id π K, LinearMap.trace_id ℂ _⟩
end GlobalTheory.LBC
