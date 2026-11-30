-- Prove2me | solution 1 for LateralTheory.E.LeafTensQIsoGenPf.flatS_of_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:41:32.354352+00:00
-- url     : https://prove2.me/submissions/16884c3a-bc40-4555-9f2e-d5cc04bbfaed

import Definitions.hex_f8.hex_c9.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensQIsoPf
import Definitions.hex_78.hex_e9.Def_Development_EtaleCohomology_TateTwists_EtaleComplexAcyclicIffLocalExactness
import Definitions.hex_45.hex_72.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensQIsoGenPf
import Theorems.hex_1c.hex_7b.Thm_LateralTheory_E_LeafTensQIsoGenPf_loc_top
import Theorems.hex_19.hex_7e.Thm_LateralTheory_EtaleFoundations_columnPf_loc_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafTensQIsoGenPf
namespace LateralTheory.E.LeafTensQIsoGenPf
theorem _root_.solution {R : Type} [CommRing R] (M : Shv R)
    (h : ∀ U : Scheme.{0}, Module.Flat (ULift.{1} R) (Sec M U)) : FlatS M := by
  refine ⟨M.obj, 𝟙 _, ?_, ?_, ?_⟩
  · intro U y
    exact loc_top U _ (fun V g => ⟨Sec.res g y, rfl⟩)
  · intro U x hx
    have hx0 : x = 0 := hx
    subst hx0
    exact loc_top U _ (fun V g => map_zero _)
  · intro U _
    exact h U
end LateralTheory.E.LeafTensQIsoGenPf
