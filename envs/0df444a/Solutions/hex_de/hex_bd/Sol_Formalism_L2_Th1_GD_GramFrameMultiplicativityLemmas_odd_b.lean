-- Prove2me | solution 1 for Formalism.L2.Th1.GD.GramFrameMultiplicativityLemmas.odd_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:29:55.949889+00:00
-- url     : https://prove2.me/submissions/ebd248d0-5941-4887-8a03-b08b4cd061a1

import Definitions.hex_e7.hex_b9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementB
import Definitions.hex_f4.hex_3f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_MulRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.H (cmL CmOK)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.L2.Th1.GD.GramFrameMultiplicativityLemmas
namespace Formalism.L2.Th1.GD.GramFrameMultiplicativityLemmas
theorem _root_.solution {a : ℕ} {b c : ℤ} {d : ℕ} (hOK : CmOK a b c d) : Odd b := by
  have h1 := hOK.1
  have h8 := hOK.2.2.1
  rcases Int.even_or_odd b with ⟨k, hk⟩ | h
  · exfalso
    have h2 : (d : ℤ) = 4 * ((a : ℤ) * c - k * k) := by
      rw [hk] at h1
      linear_combination (-1 : ℤ) * h1
    generalize (a : ℤ) * c - k * k = X at h2
    omega
  · exact h
end Formalism.L2.Th1.GD.GramFrameMultiplicativityLemmas
