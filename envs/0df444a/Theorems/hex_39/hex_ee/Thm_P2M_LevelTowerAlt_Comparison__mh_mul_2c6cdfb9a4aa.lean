-- Prove2me | Theorems.hex_39.hex_ee.Thm_P2M_LevelTowerAlt_Comparison__mh_mul_2c6cdfb9a4aa
-- name    : P2M_LevelTowerAlt_Comparison__mh_mul_2c6cdfb9a4aa
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:18:31.034585+00:00
-- url     : https://prove2.me/theorems/39eeb131-4f9a-5b26-8f48-9db690a9ae4e
-- title:
--   P2 M Level Tower Alt Comparison  mh mul 2c6cdfb9a4aa: P2 M Level Tower Alt Comparison  mh mul 2c6cdfb9a4aa
-- statement:
--   The P2 M Level Tower Alt Comparison  mh mul 2c6cdfb9a4aa construction uses the P2 M Level Tower Alt Comparison  mh mul 2c6cdfb9a4aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/MhChange.lean#L53-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/MhChange.lean#L53-L63

import Definitions.hex_4a.hex_44.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LevelFree
import Definitions.hex_35.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataIntersectionBound
import Definitions.hex_93.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionSystemHodgeDegree
import Definitions.hex_15.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TensorWedgeDetChangeStatement
import Definitions.hex_c0.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_VerticalHodgeMetricLogFormulaStatement
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
import Definitions.hex_b2.hex_4d.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_MhChange
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped ComplexOrder
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Sp Ω ⟶ X) {K : Type} [Fintype K] {J : K → Type}
  (y : (Σ k, J k) → Ω) (z : Sp ℂ ⟶ X) (w : (Σ k, J k) → ℂ)
variable {ξ y z w}

theorem P2M_LevelTowerAlt_Comparison__mh_mul_2c6cdfb9a4aa (hw : CoordsAt ξ y z w) {c : ∀ k, J k} (hc : ∀ k, w ⟨k, c k⟩ ≠ 0) {a a' : K → ℤ} {ρ ρ' : Ω} {x x' : ℝ}
    (hQ : MhQ ξ y z w c a ρ x) (hQ' : MhQ ξ y z w c a' ρ' x') : MhQ ξ y z w c (a + a') (ρ * ρ') (x * x') := by sorry

alias «LevelTowerAlt».«Comparison₂».«mh_mul» := P2M_LevelTowerAlt_Comparison__mh_mul_2c6cdfb9a4aa
