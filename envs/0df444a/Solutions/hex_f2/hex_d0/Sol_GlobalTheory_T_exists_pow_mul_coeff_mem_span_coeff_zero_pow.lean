-- Prove2me | solution 1 for GlobalTheory.T.exists_pow_mul_coeff_mem_span_coeff_zero_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:58:18.401319+00:00
-- url     : https://prove2.me/submissions/1906ea0c-88d5-4127-9ff1-27b05231f143

import Mathlib
import Definitions.hex_bf.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HighPowCoeffMemSpanPow
import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
import Definitions.hex_12.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlTowerGen
import Definitions.hex_49.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HighPowCoeffMemSpanPowStatement
import Theorems.hex_09.hex_4e.Thm_GlobalTheory_WittHighPow_high_pow_coeff_mem_span_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.WeakClosed
open scoped Topology PowerSeries.WithPiTopology
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [CharP R p] [PerfectRing R p] (x : WittVector p R) (N m : ℕ), ∃ k : ℕ, ∀ (z : WittVector p R) (n : ℕ), n < N → (x ^ k * z).coeff n ∈ Ideal.span {x.coeff 0 ^ m} := by
  first | exact @GlobalTheory.WittHighPow.high_pow_coeff_mem_span_pow | exact GlobalTheory.WittHighPow.high_pow_coeff_mem_span_pow | (intros; apply GlobalTheory.WittHighPow.high_pow_coeff_mem_span_pow <;> assumption)
end _root_.GlobalTheory.T
