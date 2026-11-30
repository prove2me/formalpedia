-- Prove2me | Theorems.hex_2d.hex_50.Thm_GlobalTheory_HighestPolynomial_totalDegree_rowSubst_le
-- name    : GlobalTheory.HighestPolynomial.totalDegree_rowSubst_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:00:45.969261+00:00
-- url     : https://prove2.me/theorems/2d50473d-cbe9-5bf6-9bcb-1ebbc35acff4
-- title:
--   Highest Polynomial: total Degree row Subst le
-- statement:
--   The Highest Polynomial construction uses the total Degree row Subst le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUnitaryGroupIntertwinerOfHighestWeightPoly.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUnitaryGroupIntertwinerOfHighestWeightPoly.lean#L36-L39

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_59.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntertwinerIrreducibleUnitaryHighestWeightStatement
import Definitions.hex_70.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryGroupIntertwinerOfHighestWeightPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix GlobalTheory.CompactHowe
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HighestPolynomial
open MvPolynomial ReciprocityTheory.PGsh

theorem GlobalTheory.HighestPolynomial.totalDegree_rowSubst_le {k : ℕ} {κ : Type} (g : Matrix (Fin k) (Fin k) ℂ)
    (P : MvPolynomial (Fin k × κ) ℂ) : (rowSubst g P).totalDegree ≤ P.totalDegree := by sorry
