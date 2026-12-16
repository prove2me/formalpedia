-- Prove2me | Theorems.hex_3a.hex_b6.Thm_GlobalTheory_DegVal_growthOn_le_compDeg
-- name    : GlobalTheory.DegVal.growthOn_le_compDeg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T22:36:46.385514+00:00
-- url     : https://prove2.me/theorems/3ab6c615-9b59-5120-8138-dc1544d9b815
-- title:
--   Deg Val: growth On le comp Deg
-- statement:
--   The Deg Val construction uses the growth On le comp Deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormGrowthLeImageDegreeLowerWeight.lean#L21-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormGrowthLeImageDegreeLowerWeight.lean#L21-L76

import Mathlib
import Definitions.hex_e7.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenRatios
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfGrowthOn
import Definitions.hex_57.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeDegreeGrowthChowFormIntegralityStatement
import Definitions.hex_30.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormGrowthOnComponentNsmulStatement
import Definitions.hex_52.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagSpaceComponentFunctionFieldFgStatement
import Definitions.hex_6b.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsRatioOnComponentOfBirationalStatement
import Definitions.hex_fe.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralInConeDegreeOfValuativeBoundStatement
import Definitions.hex_c9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormGrowthLeImageDegreeLowerWeight
import Theorems.hex_3c.hex_c1.Thm_Formalism_GradedWeylDivisibility_compDeg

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
open NumberField GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.DegCmp GlobalTheory.DegVal GlobalTheory.CovTop ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.DegVal

theorem GlobalTheory.DegVal.growthOn_le_compDeg : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r), UnfAll U → ∀ (Z : Comp Xo c) (G G' : WTZ E), Even G.2 → Even G'.2 → growthOn U Z G ≠ ⊤ → BirOn U Z G → ValMult U Z G G' → growthOn U Z G' ≤ (compDeg U Z G : ℝ≥0∞) := by sorry
