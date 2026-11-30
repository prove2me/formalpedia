-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CapelliTwoByTwo.herm_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:12:28.293696+00:00
-- url     : https://prove2.me/submissions/98d9c7bd-1c41-42ed-800b-f03537c754e4

import Definitions.hex_41.hex_47.Def_Formalism_HermitianCurvature_FrameMinor
import Definitions.hex_ba.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorRepresentations
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_fa.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliCoordinates
import Definitions.hex_ff.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AnisotropicColumnSums
import Definitions.hex_b3.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameEntries
import Definitions.hex_39.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliTwoByTwo
import Theorems.hex_ed.hex_07.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_Hpk_zero
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CapelliTwoByTwo
namespace Formalism.FourierDecayAlt.P.CapelliTwoByTwo
theorem _root_.solution {r : ℕ} {v : Fin (2 * r + 0 + 1) → ℂ} (hv : inWb 0 r v) (w : Fin (2 * r + 0 + 1) → ℂ) :
    herm (Hpk 0 r) v w = -(star (w ⟨r, by omega⟩) * v ⟨r, by omega⟩) := by
  have hmv : Hpk 0 r *ᵥ v = fun i => (if i = ⟨r, by omega⟩ then -1 else 0) * v ⟨r, by omega⟩ := by
    ext i
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single ⟨r, by omega⟩]
    · rw [Hpk_zero]
    · intro b _ hb
      have hb' : b.val ≠ r := fun h => hb (Fin.ext h)
      rw [hv b (by have := b.isLt; omega), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [herm, hmv]
  simp only [dotProduct, Pi.star_apply]
  rw [Finset.sum_eq_single ⟨r, by omega⟩]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ _) h
end Formalism.FourierDecayAlt.P.CapelliTwoByTwo
