-- Prove2me | solution 1 for GlobalTheory.QCoh.mono_pullback_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:16:52.23269+00:00
-- url     : https://prove2.me/submissions/7e25b86d-43e6-48cc-96fd-059fb11ce69f

import Mathlib
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Theorems.hex_25.hex_79.Thm_GlobalTheory_QCoh_pullback_map_app_pullbackSections
import Theorems.hex_b1.hex_8a.Thm_GlobalTheory_QCoh_isBaseChange_pullbackSections
import Theorems.hex_77.hex_02.Thm_GlobalTheory_QCoh_app_injective_of_mono
import Theorems.hex_1d.hex_ad.Thm_GlobalTheory_QCoh_mono_of_locally_app_injective
import Theorems.hex_1e.hex_50.Thm_GlobalTheory_QCoh_injective_of_isBaseChange_of_flat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite TensorProduct
universe u
noncomputable section
open GlobalTheory GlobalTheory.QCoh
variable {X Y : Scheme.{u}} {F F' : X.Modules}
variable (f : X ⟶ Y)
namespace GlobalTheory.QCoh
theorem _root_.solution [Flat f] {G G' : Y.Modules} (φ : G ⟶ G') [Mono φ] [G.IsQuasicoherent]
    [G'.IsQuasicoherent] : Mono ((Scheme.Modules.pullback f).map φ) := by
  refine mono_of_locally_app_injective _ fun W x hx ↦ ?_
  obtain ⟨U, V, hU, hV, hxU, hle, e⟩ := exists_affine_pair f x hx
  refine ⟨U, hxU, hle, ?_⟩
  letI := appLEAlgebra f e
  letI := appLEModule f ((Scheme.Modules.pullback f).obj G) e
  haveI := appLE_isScalarTower f ((Scheme.Modules.pullback f).obj G) e
  letI := appLEModule f ((Scheme.Modules.pullback f).obj G') e
  haveI := appLE_isScalarTower f ((Scheme.Modules.pullback f).obj G') e
  haveI : Module.Flat Γ(Y, V) Γ(X, U) := f.flat_appLE hV hU e
  exact injective_of_isBaseChange_of_flat (isBaseChange_pullbackSections f G hU hV e)
    (isBaseChange_pullbackSections f G' hU hV e) (homAppLinear φ V)
    (homAppLinear ((Scheme.Modules.pullback f).map φ) U)
    (pullback_map_app_pullbackSections f φ e) (app_injective_of_mono φ V)
end GlobalTheory.QCoh
