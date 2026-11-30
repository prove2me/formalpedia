-- Prove2me | Theorems.hex_47.hex_91.Thm_Formalism_L2_Geo_Def_TensorFockForm_prodMk_inj
-- name    : Formalism.L2.Geo.Def.TensorFockForm.prodMk_inj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:18:54.134494+00:00
-- url     : https://prove2.me/theorems/47919079-dace-5c6e-b0bd-7e13080def85
-- title:
--   Tensor Fock Form: prod Mk inj
-- statement:
--   The Tensor Fock Form construction uses the prod Mk inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeometryDefinitions/TensorFockHolds.lean#L31-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeometryDefinitions/TensorFockHolds.lean#L31-L31

import Definitions.hex_46.hex_9d.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_KroneckerProductDet
import Definitions.hex_0b.hex_30.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ProdFactorialSupportSubSingle
import Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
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

theorem Formalism.L2.Geo.Def.TensorFockForm.prodMk_inj (τ : T) : Function.Injective (Prod.mk τ : σ → T × σ) := by sorry
