-- Prove2me | Theorems.hex_3c.hex_fb.Thm_GlobalTheory_HilbertThetaSeries_EvenLat_blockSum
-- name    : GlobalTheory.HilbertThetaSeries.EvenLat.blockSum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T14:01:49.983055+00:00
-- url     : https://prove2.me/theorems/3cfba897-5d15-5c5e-a5d8-1eedac2e1d19
-- title:
--   Even Lat: block Sum
-- statement:
--   The Even Lat construction uses the block Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsEvenPositiveDefiniteIntMatrixDetSq.lean#L109-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsEvenPositiveDefiniteIntMatrixDetSq.lean#L109-L114

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_9f.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsEvenPositiveDefiniteIntMatrixDetSq
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_61.hex_2f.Thm_Formalism_NormUnitaryCountingLemmas_H1OnPoints_blockSum
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.EvenLat

theorem GlobalTheory.HilbertThetaSeries.EvenLat.blockSum {n : ℕ} (T S : Matrix (Fin n) (Fin n) ℤ) (m : ℕ) :
    ∑ i ∈ Finset.range m, (Matrix.fromBlocks T 0 0 S) ^ i =
      Matrix.fromBlocks (∑ i ∈ Finset.range m, T ^ i) 0 0 (∑ i ∈ Finset.range m, S ^ i) := by sorry
