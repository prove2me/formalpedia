-- Prove2me | Theorems.hex_22.hex_c2.Thm_NewmanPenrose_real_frame_pairings
-- name    : NewmanPenrose.real_frame_pairings
-- status  : Proved
-- author  : @LG
-- created : 2026-11-27T12:45:47.946931+00:00
-- url     : https://prove2.me/theorems/22c2a689-e624-427a-9622-b24931a25614
-- title:
--   The Gram table of the real frame ℓ, n, x = Re m, y = Im m
-- statement:
--   The Gram table of the real frame {ell, n, x = Re m, y = Im m}: x and y are real, mutually orthogonal, orthogonal to ell and to n, and have norm exactly 1/2 each.  This is the source's construction 'a complex null vector is then constructed by combining a pair of real, orthogonal unit space-like vectors': in the source's normalization m mbar = 1 the two spacelike vectors have norm 1/2 each (m = (theta-hat + i phi-hat)/2 with unit theta-hat, phi-hat differs only by the 1/sqrt(2) rescaling).  The values solve the two real equations m^2 = 0 and m mbar = 1 for the real and imaginary parts.
-- source:
--   Wikipedia, Newman–Penrose formalism, https://en.wikipedia.org/wiki/Newman%E2%80%93Penrose_formalism (source of the quoted statements, reproduced verbatim in the definition file) ('A complex null vector is then constructed by combining a pair of real, orthogonal unit space-like vectors.'; normalization m_a m̄^a = 1)

import Mathlib
import Definitions.hex_cd.hex_10.Def_NewmanPenrose

namespace NewmanPenrose

/-! The Gram table of the real frame {ℓ, n, x = Re m, y = Im m}: x and y are
real, orthogonal, and have norm 1/2 each — the source's "a complex null vector
is then constructed by combining a pair of real, orthogonal unit space-like
vectors", m = (θ̂ + i φ̂)/2 in its normalization m m̄ = 1. -/

theorem real_frame_pairings (T : NewmanPenrose.NullTetrad) :
    NewmanPenrose.minkC (NewmanPenrose.xVec T) (NewmanPenrose.xVec T) = 1 / 2
    ∧ NewmanPenrose.minkC (NewmanPenrose.yVec T) (NewmanPenrose.yVec T) = 1 / 2
    ∧ NewmanPenrose.minkC (NewmanPenrose.xVec T) (NewmanPenrose.yVec T) = 0
    ∧ NewmanPenrose.minkC T.l (NewmanPenrose.xVec T) = 0
    ∧ NewmanPenrose.minkC T.l (NewmanPenrose.yVec T) = 0
    ∧ NewmanPenrose.minkC T.n (NewmanPenrose.xVec T) = 0
    ∧ NewmanPenrose.minkC T.n (NewmanPenrose.yVec T) = 0
    ∧ NewmanPenrose.IsReal (NewmanPenrose.xVec T)
    ∧ NewmanPenrose.IsReal (NewmanPenrose.yVec T) := by
  sorry

end NewmanPenrose
