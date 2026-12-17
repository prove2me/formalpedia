-- Prove2me | Theorems.hex_08.hex_12.Thm_GlobalTheory_FlatModel_Proj_exists_dual
-- name    : GlobalTheory.FlatModel.Proj.exists_dual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:08:37.55067+00:00
-- url     : https://prove2.me/theorems/0812c5e6-8550-5ecc-946a-e2f5a337a342
-- title:
--   Proj: exists dual
-- statement:
--   The Proj construction uses the exists dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectionStatementHolds.lean#L16-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectionStatementHolds.lean#L16-L56

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_35.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralFrameValuationBound
import Definitions.hex_9c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectionStatementHolds
import Theorems.hex_da.hex_8b.Thm_GlobalTheory_SS_StalkDer_exists_dual
import Theorems.hex_6f.hex_23.Thm_GlobalTheory_Toroidal_IsPartOfBasis_exists_dual
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory Limits AlgebraicGeometry NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LineNorm
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv actR)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FlatModel GlobalTheory.FlatModel.Proj

theorem GlobalTheory.FlatModel.Proj.exists_dual {O κ : Type} [CommRing O] [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℤ O)
    (hd : Algebra.discr ℤ b ≠ 0) :
    ∃ c : κ → O, (∀ a k, a * c k = ∑ i, b.repr (a * b i) k • c i) ∧
      ∑ i, c i * b i = ((Algebra.discr ℤ b : ℤ) : O) := by sorry
