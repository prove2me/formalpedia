-- Prove2me | Theorems.hex_0c.hex_a9.Thm_GlobalTheory_FrameRead_gaStar_conj_eq_letAct
-- name    : GlobalTheory.FrameRead.gaStar_conj_eq_letAct
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:51:35.37497+00:00
-- url     : https://prove2.me/theorems/0ca95f26-c5dc-497d-ba28-8a960a418fb7
-- title:
--   Frame Read: ga Star conj eq let Act
-- statement:
--   The Frame Read construction uses the ga Star conj eq let Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/InPsiOrConjugateUnit.lean#L22-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/InPsiOrConjugateUnit.lean#L22-L56

import Mathlib
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_ee.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InPsiOrInPsiConjugate
import Definitions.hex_da.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InPsiOrConjugateUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.FrameRead
open scoped Classical
set_option autoImplicit false
open GlobalTheory GlobalTheory.FrameRead

theorem GlobalTheory.FrameRead.gaStar_conj_eq_letAct : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (n : ℕ) (Ix : Type) [Fintype Ix] (pl : Ix → (E →+* ℂ)), IsEnum H pl → Dw.p + Dw.q ≤ n → ∀ (l : Level H) (c : Coeff l) (ga : Matrix (Fin n) (Fin n) E) (h : IsUnit ga.det), ga.conjTranspose * ga = 1 → gaStar (Dw := Dw) c (ga.map (IsCMField.complexConj E)) = letAct Dw pl c.F (invTrK (embGL (fun t => embF c (pl t)) (Matrix.nonsingInvUnit ga h))) := by sorry
