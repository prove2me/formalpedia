-- Prove2me | Theorems.hex_36.hex_ca.Thm_GlobalTheory_SUVol_mul_twist_map_conj
-- name    : GlobalTheory.SUVol.mul_twist_map_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:43:46.409192+00:00
-- url     : https://prove2.me/theorems/36ca28c2-c26b-5d60-9f20-08a7b1e24af0
-- title:
--   SUVol: mul twist map conj
-- statement:
--   The SUVol construction uses the mul twist map conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDensityOfImmersion.lean#L145-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDensityOfImmersion.lean#L145-L151

import Mathlib
import Definitions.hex_da.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompactDualHaar_372789bc53a272b8
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_ac.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousMatExp
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDensityOfImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SUVol
open MeasureTheory Filter Topology Matrix Metric Set
open scoped ENNReal NNReal
variable {r : ℕ}
variable {H : Matrix (Fin r) (Fin r) ℂ}

theorem GlobalTheory.SUVol.mul_twist_map_conj (hh : H.IsHermitian) (hH : H.det ≠ 0) (A : Matrix (Fin r) (Fin r) ℂ) :
    H * (twist H A).map (starRingEnd ℂ) = -(Aᵀ * H) := by sorry
