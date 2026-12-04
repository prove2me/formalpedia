-- Prove2me | Theorems.hex_2c.hex_06.Thm_GlobalTheory_LieMet_dualGram_posDef
-- name    : GlobalTheory.LieMet.dualGram_posDef
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:45:49.998316+00:00
-- url     : https://prove2.me/theorems/2c06564c-3d84-5705-b454-74f60cd87797
-- title:
--   Lie Met: dual Gram pos Def
-- statement:
--   The Lie Met construction uses the dual Gram pos Def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsBlockMetricDiagForm.lean#L58-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsBlockMetricDiagForm.lean#L58-L58

import Mathlib
import Definitions.hex_20.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeE
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_51.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorsUniversalBasis
import Definitions.hex_96.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBlockMetricDiagForm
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj GlobalTheory.CxPts
open scoped ComplexOrder
open GlobalTheory GlobalTheory.LieMet
attribute [local instance] Over.cartesianMonoidalCategory
variable {M : Type} [AddCommGroup M] [Module ℂ M] {n : Type} [Fintype n]
variable [DecidableEq n]

theorem GlobalTheory.LieMet.dualGram_posDef {A : Matrix n n ℂ} (hA : A.PosDef) : (dualGram A).PosDef := by sorry
