-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ClearsDen_mul_left_c2d720598446
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:55:36.470568+00:00
-- url     : https://prove2.me/submissions/6d748bdb-948a-4908-9676-6db48609fe8f

import Mathlib
import Definitions.hex_d1.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace ClearsDen
theorem _root_.solution {s : ℕ} {d : ℕ} {q : MvPolynomial (Fin s) ℚ} (h : ClearsDen d q) (e : ℕ) :
    ClearsDen (e * d) q := by
  intro μ
  obtain ⟨k, hk⟩ := h μ
  exact ⟨e * k, by push_cast; rw [mul_assoc, hk]⟩
end ClearsDen
end GroundTheory.Heights₂.Heights
