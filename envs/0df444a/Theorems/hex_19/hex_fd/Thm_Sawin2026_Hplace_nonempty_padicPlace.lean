-- Prove2me | Theorems.hex_19.hex_fd.Thm_Sawin2026_Hplace_nonempty_padicPlace
-- name    : Sawin2026.Hplace.nonempty_padicPlace
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T16:42:05.908266+00:00
-- url     : https://prove2.me/theorems/19fd6cbe-39d0-5aee-8100-7948b8893943
-- title:
--   Every prime carries a GRHLean p-adic place
-- statement:
--   For every prime $p$ there is a ring homomorphism $\iota_p:\mathbb C\to\mathbb C_p$, that is, an instance of GRHLean's class PadicPlace $p$ (definition GRHLeanT016).
--   It follows from the field isomorphism $\mathbb C\cong\mathbb C_p$. The result shows that the PadicPlace hypotheses in GRHLean (for example in Data.IndexLe) can always be met. This is a classical fact, not Theorem C.
-- source:
--   Classical: Steinitz's classification of algebraically closed fields (characteristic 0, equal uncountable cardinality implies isomorphic); in Mathlib as IsAlgClosed.ringEquiv_of_equiv_of_charZero, with IsAlgClosed ℂ_[p] from Mathlib.NumberTheory.Padics.Complex. Formalized here because GRHLean's PadicPlace class is inhabited only through such an embedding; context: K. Pratt, 'GRH from A, B, C' (Dec 2026) and W. Sawin's replies on the GRH Polymath Zulip.

import Definitions.hex_70.hex_af.Def_GRHLeanT016
-- GRHLean (Def_GRHLeanT000) makes Classical.decEq a global instance; undo it here.
attribute [-instance] Classical.decEq Classical.propDecidable

namespace Sawin2026.Hplace

theorem nonempty_padicPlace (p : ℕ) [Fact p.Prime] : Nonempty (GRHLean.PadicPlace p) := by sorry

end Sawin2026.Hplace
