-- Prove2me | Theorems.hex_2e.hex_89.Thm_P2M_GlobalTheory_ChernTransfer_ev_app__e8285a91bbf6
-- name    : P2M_GlobalTheory_ChernTransfer_ev_app__e8285a91bbf6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:48:58.31014+00:00
-- url     : https://prove2.me/theorems/2e890a89-f068-5aa9-b75e-12e8b5e91156
-- title:
--   P2 M Global Theory Chern Transfer ev app  e8285a91bbf6: P2 M Global Theory Chern Transfer ev app  e8285a91bbf6
-- statement:
--   The P2 M Global Theory Chern Transfer ev app  e8285a91bbf6 construction uses the P2 M Global Theory Chern Transfer ev app  e8285a91bbf6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AnalyticWeightLinearComb.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AnalyticWeightLinearComb.lean#L29-L32

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_eb.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AnalyticWeightLinearComb
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V cHess)
open GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.CxPts
open scoped ContDiff ENNReal
open GlobalTheory GlobalTheory.ChernTransfer
variable {k k' : Type} [CommRing k] [CommRing k'] {X Y : Scheme.{0}} {p : X ⟶ Sp k} {q : Y ⟶ Sp k'}
  {σ : k →+* ℂ} {σ' : k' →+* ℂ} {D : ℕ} {j : Y ⟶ X} {Φ : CxPts q σ' ≃ₜ CxPts p σ}
  (hΦ : ∀ z, (Φ z).1 = z.1 ≫ j) {B : LB X} {φ : Weight p σ B}
include hΦ

theorem P2M_GlobalTheory_ChernTransfer_ev_app__e8285a91bbf6 (W : X.Opens) (g : Γ(X, W)) (z : CxPts q σ') :
    ev q σ' (j ⁻¹ᵁ W) (j.app W g) z = ev p σ W g (Φ z) := by sorry

alias «GlobalTheory».«ChernTransfer».«ev_app'» := P2M_GlobalTheory_ChernTransfer_ev_app__e8285a91bbf6
