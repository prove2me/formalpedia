-- Prove2me | solution 1 for LateralTheory.E.LocPowPf.pow_eq_one_of_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:28:15.462443+00:00
-- url     : https://prove2.me/submissions/6c8b5f46-a1e8-42e6-8d65-2f989be694c2

import Definitions.hex_db.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_AugBijPf
import Definitions.hex_10.hex_29.Def_Development_EtaleCohomology_EtaleSheaves_LocPowPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial IsLocalRing
open LateralTheory LateralTheory.E LateralTheory.E.LocPowPf
namespace LateralTheory.E.LocPowPf
theorem _root_.solution {q : ℕ} {A : Type} [CommRing A] (ξ : A) (h : aeval ξ (cyclotomic q ℤ) = 0) : ξ ^ q = 1 := by
  obtain ⟨p, hp⟩ := cyclotomic.dvd_X_pow_sub_one q ℤ
  have := congrArg (aeval ξ) hp
  rw [map_mul, h, zero_mul, map_sub, map_pow, aeval_X, map_one] at this
  exact sub_eq_zero.1 this
end LateralTheory.E.LocPowPf
