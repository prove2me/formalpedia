-- Prove2me | Theorems.hex_17.hex_02.Thm_Kyprianou_Ch06_Bridges_complInterV2
-- name    : Kyprianou.Ch06.Bridges.complInterV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T08:13:05.056932+00:00
-- url     : https://prove2.me/theorems/17022075-15d8-5f57-adfe-6799b5de2652
-- title:
--   Complement of intersection is union of complements
-- statement:
--   De Morgan law for sets: the complement of an intersection is the union of complements. Supports prior/tail partition complement reasoning for strict-tail regeneration.
-- source:
--   Standard set De Morgan law needed for Kyprianou (2006) Theorem 6.15 strict-tail partition complements; supports e7998f18 prior/tail disjointness and union cover arguments.

import Mathlib
set_option autoImplicit false
open Set

namespace Kyprianou.Ch06.Bridges

theorem complInterV2 {a : Type} (A B : Set a) : (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := by sorry

end Kyprianou.Ch06.Bridges
