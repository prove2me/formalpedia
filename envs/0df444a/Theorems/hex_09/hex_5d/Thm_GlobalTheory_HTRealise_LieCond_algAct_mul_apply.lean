-- Prove2me | Theorems.hex_09.hex_5d.Thm_GlobalTheory_HTRealise_LieCond_algAct_mul_apply
-- name    : GlobalTheory.HTRealise.LieCond.algAct_mul_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T01:03:57.491481+00:00
-- url     : https://prove2.me/theorems/095d2129-b0e0-54e3-8d84-9baf48bab88d
-- title:
--   Lie Cond: alg Act mul apply
-- statement:
--   The Lie Cond construction uses the alg Act mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualNumberGraphFiltrationLieOfMapIntoHodge.lean#L159-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualNumberGraphFiltrationLieOfMapIntoHodge.lean#L159-L162

import Mathlib
import Definitions.hex_89.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoords
import Definitions.hex_4b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CanonicalOfAbelianDeRham_c9016fb181591eb4
import Definitions.hex_6b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberGraphFiltrationLieOfMapIntoHodge
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
noncomputable section
open GlobalTheory GlobalTheory.HTRealise GlobalTheory.HTRealise.LieCond
variable {p : ℕ} [Fact p.Prime] {D : GlobalTheory.UPel.HT.Datum p} {R : Type} [CommRing R] {b : GlobalTheory.UPel.HT.Base D R}
  {N : ℕ} {k : Type} [Field k] {s : Sp k ⟶ Sp R}

theorem GlobalTheory.HTRealise.LieCond.algAct_mul_apply (o₀ : GlobalTheory.UPel.HT.Obj b N s) (g h : MonoidAlgebra k (𝓞 D.F)) (z : HdR o₀.A) :
    algAct o₀ (g * h) z = algAct o₀ g (algAct o₀ h z) := by sorry
