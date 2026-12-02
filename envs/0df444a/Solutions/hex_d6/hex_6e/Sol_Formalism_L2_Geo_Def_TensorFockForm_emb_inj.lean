-- Prove2me | solution 1 for Formalism.L2.Geo.Def.TensorFockForm.emb_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T14:10:32.687434+00:00
-- url     : https://prove2.me/submissions/a86607a1-3346-4ab8-b41d-05565d4ed993

import Definitions.hex_46.hex_9d.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_KroneckerProductDet
import Definitions.hex_0b.hex_30.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ProdFactorialSupportSubSingle
import Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
import Theorems.hex_d6.hex_0f.Thm_Formalism_L2_Geo_Def_TensorFockForm_emb_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial
open scoped Kronecker
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.Def
open Formalism.L2.Geo.Def.TensorFockForm
open Formalism.REAL
variable {T σ : Type} [Fintype T] [DecidableEq T]
namespace Formalism.L2.Geo.Def.TensorFockForm
theorem _root_.solution : Function.Injective (emb : (T → σ →₀ ℕ) → T × σ →₀ ℕ) := by
  intro g h hgh
  funext τ
  ext k
  rw [← emb_apply g τ k, ← emb_apply h τ k, hgh]
end Formalism.L2.Geo.Def.TensorFockForm
