-- Prove2me | Theorems.hex_1e.hex_28.Thm_RomanivSagan2026_abelian
-- name    : RomanivSagan2026.abelian
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T17:31:41.759331+00:00
-- url     : https://prove2.me/theorems/1e281fb6-03b8-5151-a335-b4597183116b
-- title:
--   Proposition 1(1): in abelian rings U_reg = S_reg and the two strong clear classes agree
-- statement:
--   If every idempotent of $R$ is central, then every unit-regular element is strongly regular (and conversely), and $\mathrm{SClear}_{ur}(R)=\mathrm{SClear}_{sr}(R)$.
-- source:
--   O. Romaniv, A. Sagan, Strongly clear rings and strongly clear matrices over local rings and integral domains, arXiv:2612.05413v1 (2026), Section 2, Proposition 1(1)

import Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
import Mathlib

namespace RomanivSagan2026

open Matrix

theorem abelian {R : Type*} [Ring R] (hR : IsAbelianRing R) :
    (∀ r : R, IsUnitRegular r ↔ IsStronglyRegular r) ∧
    ∀ a : R, IsSClearUR a ↔ IsSClearSR a := by sorry

end RomanivSagan2026
