-- Prove2me | Theorems.hex_3a.hex_48.Thm_P2M_Formalism_MainNotions_BridgeLemma__deg_isFdeg_cayley_cfce54082bda
-- name    : P2M_Formalism_MainNotions_BridgeLemma__deg_isFdeg_cayley_cfce54082bda
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:00:36.720879+00:00
-- url     : https://prove2.me/theorems/3a48dc53-46e2-52dd-9172-37799efc8be9
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  deg is Fdeg cayley cfce54082bda: P2 M Formalism Main Notions Bridge Lemma  deg is Fdeg cayley cfce54082bda
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  deg is Fdeg cayley cfce54082bda construction uses the P2 M Formalism Main Notions Bridge Lemma  deg is Fdeg cayley cfce54082bda property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/DegIsFdegCayley.lean#L74-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/DegIsFdegCayley.lean#L74-L133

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

theorem P2M_Formalism_MainNotions_BridgeLemma__deg_isFdeg_cayley_cfce54082bda {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (m : Measure (Formalism.REAL.UJ ε))
    (σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H))
    (P P' : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (hP : IsCayley k r ε P) (hP' : IsCayley k r ε P')
    (hrep : IsURepOn (UJset ε) (fun g => σ (P'⁻¹ * g * P'))) (d : ℝ)
    (hd : IsFdeg m (fun g => σ (P⁻¹ * g * P)) d) : IsFdeg m (fun g => σ (P'⁻¹ * g * P')) d := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«deg_isFdeg_cayley» := P2M_Formalism_MainNotions_BridgeLemma__deg_isFdeg_cayley_cfce54082bda
