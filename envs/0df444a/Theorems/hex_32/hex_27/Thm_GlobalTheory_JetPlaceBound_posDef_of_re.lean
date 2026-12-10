-- Prove2me | Theorems.hex_32.hex_27.Thm_GlobalTheory_JetPlaceBound_posDef_of_re
-- name    : GlobalTheory.JetPlaceBound.posDef_of_re
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T19:09:43.738825+00:00
-- url     : https://prove2.me/theorems/3227a166-ce11-5bb4-b779-d096b7dbf151
-- title:
--   Jet Place Bound: pos Def of re
-- statement:
--   The Jet Place Bound construction uses the pos Def of re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFunctionRankBoundSetup.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFunctionRankBoundSetup.lean#L35-L41

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_6b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaJetMeanL2Bound
import Definitions.hex_05.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionRankBoundSetup
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.JetPlaceBound

theorem GlobalTheory.JetPlaceBound.posDef_of_re {g : ℕ} {Hm : Matrix (Fin g) (Fin g) ℂ} (h1 : Hm.IsHermitian)
    (h2 : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (z ⬝ᵥ Hm.mulVec (star z)).re) : Hm.PosDef := by sorry
