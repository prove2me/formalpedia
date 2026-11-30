-- Prove2me | Theorems.hex_18.hex_b4.Thm_P2M_Formalism_MainNotions_BridgeLemma__deg_fdegOf_smul_0b6d3ed1c7e0
-- name    : P2M_Formalism_MainNotions_BridgeLemma__deg_fdegOf_smul_0b6d3ed1c7e0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:22.332442+00:00
-- url     : https://prove2.me/theorems/18b45e73-bfc7-56a3-9fa9-c408340bf66f
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  deg fdeg Of smul 0b6d3ed1c7e0: P2 M Formalism Main Notions Bridge Lemma  deg fdeg Of smul 0b6d3ed1c7e0
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  deg fdeg Of smul 0b6d3ed1c7e0 construction uses the P2 M Formalism Main Notions Bridge Lemma  deg fdeg Of smul 0b6d3ed1c7e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/DegIsFdegCayley.lean#L51-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/DegIsFdegCayley.lean#L51-L57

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

theorem P2M_Formalism_MainNotions_BridgeLemma__deg_fdegOf_smul_0b6d3ed1c7e0 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (c : NNReal) (hc : 0 < c)
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (v : H) :
    fdegOf (Formalism.REAL.muG ε) σ v = (c : ℝ) * fdegOf (((c : NNReal) : ℝ≥0∞) • Formalism.REAL.muG ε) σ v := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«deg_fdegOf_smul» := P2M_Formalism_MainNotions_BridgeLemma__deg_fdegOf_smul_0b6d3ed1c7e0
