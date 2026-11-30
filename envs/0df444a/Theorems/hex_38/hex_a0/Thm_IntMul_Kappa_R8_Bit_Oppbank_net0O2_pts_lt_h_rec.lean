-- Prove2me | Theorems.hex_38.hex_a0.Thm_IntMul_Kappa_R8_Bit_Oppbank_net0O2_pts_lt_h_rec
-- name    : IntMul.Kappa.R8.Bit.Oppbank.net0O2_pts_lt_h_rec
-- status  : Proved
-- author  : @Ethan Cheung Wang
-- created : 2026-11-15T06:46:52.479701+00:00
-- url     : https://prove2.me/theorems/38a0d785-d603-4e57-a944-c9c4ad206d86
-- title:
--   pts of densified LocSlots lie strictly below h (QHNetRec)
-- statement:
--   Every densified LocSlots point index $\mathrm{pts}(T,k)$ for $T<v=1771$ and $k<3$ is strictly below $h=23$.
--
--   Formally,
--   $$
--   \forall\, T < v,\ \forall\, k < 3,\qquad \mathrm{pts}(T,k) < h.
--   $$
--
--   Used by `scat`/`rdS` wires in $W_{1F}$ (via $w_T$).
--
--   Formalization Note. Chunked `decide` over the TPTS table (no `native_decide`).
--
--   This is the same slot-bound certificate as `net0O2_pts_lt_h`, restated against the total-decoder fork `IntMul_Kappa_R8_Data_BitOppbankQHNetRec` (the accessors `retS`, `srcS`, `injS`, and `pts` are unchanged; only the GREC decoder is total). It does not import the parent module `Definitions.Def_IntMul_Kappa_R8_Data_BitOppbankQHNet`.
-- source:
--   IntMul Kappa R8 Bit Oppbank FormalOK densify: LocSlots numeral certificates Restated on QHNetRec (Nat.rec chunkDec fork d127abea) as IntMul.Kappa.R8.Bit.Oppbank.net0O2_pts_lt_h_rec; does not close the parent theorem.

import Definitions.hex_25.hex_41.Def_IntMul_Kappa_R6_Defs4
import Definitions.hex_d1.hex_27.Def_IntMul_Kappa_R8_Data_BitOppbankQHNetRec
import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace IntMul.Kappa.R8.Bit.Oppbank
open IntMul.Kappa.R8.Bit.Oppbank.NB
open IntMul.Kappa.R8.Bit.Oppbank (h v)
theorem net0O2_pts_lt_h_rec (T k : ℕ) (hT : T < v) (hk : k < 3) : pts T k < h := by sorry
end IntMul.Kappa.R8.Bit.Oppbank
