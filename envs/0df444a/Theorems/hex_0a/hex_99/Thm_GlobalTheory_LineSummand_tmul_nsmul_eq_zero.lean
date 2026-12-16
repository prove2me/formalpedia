-- Prove2me | Theorems.hex_0a.hex_99.Thm_GlobalTheory_LineSummand_tmul_nsmul_eq_zero
-- name    : GlobalTheory.LineSummand.tmul_nsmul_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:44:13.956839+00:00
-- url     : https://prove2.me/theorems/0a998941-c7b9-5b0a-a028-0d8bddf947e2
-- title:
--   Line Summand: tmul nsmul eq zero
-- statement:
--   The Line Summand construction uses the tmul nsmul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TmulEqZeroOfMemSmulTop.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TmulEqZeroOfMemSmulTop.lean#L15-L18

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsExtendResidue
import Definitions.hex_10.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TmulEqZeroOfMemSmulTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open scoped TensorProduct
open GlobalTheory.EigenSplit GlobalTheory.HTLat GlobalTheory.TotalFrame
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LineSummand
variable {O X k : Type} [CommRing O] [AddCommGroup X] [Module O X] [Field k] {p : ℕ} [CharP k p]

theorem GlobalTheory.LineSummand.tmul_nsmul_eq_zero (c : k) (y : X) : c ⊗ₜ[ℤ] (p • y) = 0 := by sorry
