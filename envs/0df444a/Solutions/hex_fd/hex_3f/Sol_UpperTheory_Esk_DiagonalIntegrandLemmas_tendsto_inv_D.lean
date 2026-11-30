-- Prove2me | solution 1 for UpperTheory.Esk.DiagonalIntegrandLemmas.tendsto_inv_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:23:47.458082+00:00
-- url     : https://prove2.me/submissions/b1515f31-824f-4281-b2d7-54c3a8db1bf6

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_a3.hex_a7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalIntegrandVanishesProof
import Theorems.hex_aa.hex_40.Thm_UpperTheory_Esk_DiagonalIntegrandLemmas_tendsto_norm_D

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.DiagonalIntegrandLemmas
namespace UpperTheory.Esk.DiagonalIntegrandLemmas
theorem _root_.solution {A s : ℝ} (hA : A ≠ 0) {l : Filter ℝ} (hl : Tendsto (fun x : ℝ => |x|) l atTop)
    (n : ℕ) : Tendsto (fun x => (D A s x ^ (n + 1))⁻¹) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (Nat.succ_ne_zero n)).comp
    (tendsto_norm_D (s := s) hA hl))).congr fun x => ?_
  simp [norm_inv, norm_pow]
end UpperTheory.Esk.DiagonalIntegrandLemmas
