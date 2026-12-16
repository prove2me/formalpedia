-- Prove2me | Theorems.hex_26.hex_9f.Thm_GlobalTheory_FlagEmb_GradedNorm_norm_plk_max
-- name    : GlobalTheory.FlagEmb.GradedNorm.norm_plk_max
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:19:27.363898+00:00
-- url     : https://prove2.me/theorems/269f3e39-4667-5855-91fe-125d7a69358c
-- title:
--   Graded Norm: norm plk max
-- statement:
--   The Graded Norm construction uses the norm plk max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SInfMulNormPlk.lean#L44-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SInfMulNormPlk.lean#L44-L60

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_94.hex_18.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIntegralPivotDecomposition
import Definitions.hex_5c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SInfMulNormPlk
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.FlagEmb GlobalTheory.FlagEmb.GradedNorm
open Matrix

theorem GlobalTheory.FlagEmb.GradedNorm.norm_plk_max {C : Type} [NontriviallyNormedField C] (W : ValuationSubring C)
    (hW : ∀ x, x ∈ W ↔ ‖x‖ ≤ 1) {M n : ℕ} (c : Fin n → Fin (M + 1) → C) (ι : Fin n → Fin (M + 1))
    (u : Matrix (Fin (M + 1)) (Fin n) C) (b : Matrix (Fin n) (Fin n) C) (huW : ∀ i j, u i j ∈ W)
    (hu0 : ∀ i j : Fin n, i < j → u (ι i) j = 0) (hu1 : ∀ i, u (ι i) i = 1) (hb : b.BlockTriangular id)
    (hc : (Matrix.of c)ᵀ = u * b) {k : ℕ} (hk : k ≤ n) (q₀ : Fin (plN M k + 1))
    (hq : ∀ q, ‖plk c (Fin.castLE hk) q‖ ≤ ‖plk c (Fin.castLE hk) q₀‖) :
    ‖plk c (Fin.castLE hk) q₀‖ = ∏ l : Fin k, ‖b (Fin.castLE hk l) (Fin.castLE hk l)‖ := by sorry
