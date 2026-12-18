-- Prove2me | Theorems.hex_2c.hex_3d.Thm_UpperTheory_holomorphic_reduction_span
-- name    : UpperTheory.holomorphic_reduction_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:31:44.166479+00:00
-- url     : https://prove2.me/theorems/2c3dc490-cd19-527a-a2d9-b90a75b8cbcf
-- title:
--   Upper Theory: holomorphic reduction span
-- statement:
--   The Upper Theory construction uses the holomorphic reduction span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/HolomorphicReductionSpan.lean#L134-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/HolomorphicReductionSpan.lean#L134-L137

import Mathlib
import Definitions.hex_13.hex_79.Def_Development_AutomorphicArithmetic_LocalEmbeddings_FamArc
import Definitions.hex_74.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsExtendVanishCompactifiedFlagSpace
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_b2.hex_ff.Def_Development_AutomorphicArithmetic_DivisorFrames_HolomorphicReductionSpan
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi

theorem UpperTheory.holomorphic_reduction_span :
    ∀ (D : D7) (T : Core D) (j : ℕ) (Y : Deep T j) (e : ℕ) (o : ℝ), Y.Good e o → ∀ (Z : Comp Y.d.Xo₂ Y.d.c₂) (TF : GlobalTheory.CompHS.TorFlag Y.d.Xo₂ Y.d.c₂) (la : GlobalTheory.AllWt.Weight (T.Q.Dw j)) (σ : Y.d.c₂.F →+* ℂ), GoodEmb Y.d.c₂ σ → ∀ (m : ℕ) (ε : Fin m → ℂ) (g : Fin m → secZ Y.d.Xo₂ Y.d.c₂ (exOf (T.Q.Dw j) la 0)), (∑ i, ε i • rdU (Y.U σ) (g i : Rul Y.d.Xo₂ Y.d.c₂)) ∈ holSub (Y.U σ).X (modelWt (Y.U σ) (wtOf (T.Q.Dw j) la 0)) → GlobalTheory.CompHS.FamArcZero TF.X Z la σ ε (fun i => GlobalTheory.CompHS.sec₀ TF.X Z _ (g i)) := by sorry
