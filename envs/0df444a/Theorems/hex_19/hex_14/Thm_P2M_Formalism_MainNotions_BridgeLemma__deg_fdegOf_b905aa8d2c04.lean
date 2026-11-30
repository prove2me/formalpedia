-- Prove2me | Theorems.hex_19.hex_14.Thm_P2M_Formalism_MainNotions_BridgeLemma__deg_fdegOf_b905aa8d2c04
-- name    : P2M_Formalism_MainNotions_BridgeLemma__deg_fdegOf_b905aa8d2c04
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:58:41.871136+00:00
-- url     : https://prove2.me/theorems/1914463b-165a-5d61-b7e8-1bc7d2380e69
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  deg fdeg Of b905aa8d2c04: P2 M Formalism Main Notions Bridge Lemma  deg fdeg Of b905aa8d2c04
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  deg fdeg Of b905aa8d2c04 construction uses the P2 M Formalism Main Notions Bridge Lemma  deg fdeg Of b905aa8d2c04 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/DegIsFdegCayley.lean#L16-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/DegIsFdegCayley.lean#L16-L38

import Definitions.hex_e4.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyStatementOfAbsAndVandermonde
import Definitions.hex_c5.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ProductLValuesPolynomialBound
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_fd.hex_75.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DegIsFdegCayley
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma MeasureTheory
open scoped InnerProductSpace ENNReal Matrix
variable {n : ℕ} {ε : Fin n → Bool}

theorem P2M_Formalism_MainNotions_BridgeLemma__deg_fdegOf_b905aa8d2c04 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure (Formalism.REAL.UJ ε)) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (d : ℝ) (w : H)
    (h : IsFdeg μ σ d) (hw : w ≠ 0) : fdegOf μ σ w = d := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«deg_fdegOf» := P2M_Formalism_MainNotions_BridgeLemma__deg_fdegOf_b905aa8d2c04
