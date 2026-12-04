-- Prove2me | Theorems.hex_31.hex_62.Thm_Formalism_FourierDecayAlt_P_CutBP_pdDual_of_pdOn
-- name    : Formalism.FourierDecayAlt.P.CutBP.pdDual_of_pdOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:19:25.304804+00:00
-- url     : https://prove2.me/theorems/3162edf3-791a-5063-a454-2ce214d40cf3
-- title:
--   Cut BP: pd Dual of pd On
-- statement:
--   The Cut BP construction uses the pd Dual of pd On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermMean.lean#L89-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermMean.lean#L89-L112

import Definitions.hex_e7.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermParts
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_80.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AverageOne
import Definitions.hex_70.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeanBoundsLimits
import Definitions.hex_7f.hex_b5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermMean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.crystallineComparison Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.CutBP.pdDual_of_pdOn (ω₁ ω₂ : ℂ) (T : Set (V 1)) (A0 : V 1 → ℂ) (hA0 : PDOn T A0) (φ : ℂ → V 1)
    (hφ : Function.Injective φ) (hlin : ∀ a b, φ (a - b) = φ a - φ b)
    (hmem : ∀ σ, TBB.InDual ω₁ ω₂ σ → φ σ ∈ T) (c0 : ℝ) (hc0 : 0 ≤ c0) :
    PDDual ω₁ ω₂ (fun σ => (c0 : ℂ) * A0 (φ σ)) := by sorry
