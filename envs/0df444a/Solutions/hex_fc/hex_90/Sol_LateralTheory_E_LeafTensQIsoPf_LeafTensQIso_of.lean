-- Prove2me | solution 1 for LateralTheory.E.LeafTensQIsoPf.LeafTensQIso_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:01:40.990159+00:00
-- url     : https://prove2.me/submissions/2d304bdd-6e11-4159-aea2-de0226a5ffe6

import Definitions.hex_b6.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_LeafExtTensPf
import Definitions.hex_f8.hex_c9.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensQIsoPf
import Theorems.hex_82.hex_a2.Thm_LateralTheory_E_LeafTensQIsoPf_resAug_quasiIso
import Theorems.hex_11.hex_50.Thm_LateralTheory_E_LeafTensQIsoPf_res_strictlyGE
import Theorems.hex_3d.hex_89.Thm_LateralTheory_E_LeafTensQIsoPf_sgl_strictlyGE
import Theorems.hex_61.hex_f6.Thm_LateralTheory_E_LeafExtTensPf_res_injective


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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTensQIsoPf
namespace LateralTheory.E.LeafTensQIsoPf
theorem _root_.solution (hgen : LeafTensQIsoGen) (hinj : LeafSecInj) (hflat : LeafZModInjFlat) :
    LateralTheory.E.LeafExtTensPf.LeafTensQIso := by
  intro q _ i S T σ τ hσ hτ ι hι
  exact hgen (ZMod q) (resAug (tw q 0)) (resAug_quasiIso _ _) (sgl_strictlyGE _ _) (res_strictlyGE _ _)
    (res_strictlyGE _ _) (fun n U => hflat q _ (hinj _ _ (LateralTheory.E.LeafExtTensPf.res_injective _ _ n) U)) σ τ hσ hτ ι hι
end LateralTheory.E.LeafTensQIsoPf
