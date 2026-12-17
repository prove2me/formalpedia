-- Prove2me | Theorems.hex_2a.hex_e0.Thm_Sublemma_MO_mo_261948
-- name    : Sublemma.MO.mo_261948
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:30.218484+00:00
-- url     : https://prove2.me/theorems/2ae0cd6f-e5ae-55fc-97a0-5b2d84610ffc
-- title:
--   A[[T]] Noetherian implies A[T] Noetherian
-- statement:
--   # A[[T]] Noetherian implies A[T] Noetherian
--
--   Source: https://mathoverflow.net/questions/261948
--
--   The question asks whether Noetherianity of A[T] follows from Noetherianity of A[[T]] without invoking
--   Hilbert's basis theorem. Formalized: for a commutative ring A, if A[[T]] is Noetherian then so is A[T].
-- source:
--   https://mathoverflow.net/questions/261948

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_261948 : ∀ (A : Type*) [CommRing A], IsNoetherianRing (PowerSeries A) →
    IsNoetherianRing (Polynomial A) := by sorry
end Sublemma.MO
