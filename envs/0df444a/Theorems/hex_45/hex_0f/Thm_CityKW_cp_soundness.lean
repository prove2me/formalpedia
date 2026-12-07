-- Prove2me | Theorems.hex_45.hex_0f.Thm_CityKW_cp_soundness
-- name    : CityKW.cp_soundness
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:25:10.51745+00:00
-- url     : https://prove2.me/theorems/450f5053-649c-5703-bd73-45ae4b37cb78
-- title:
--   Chaum–Pedersen is sound with error $1/|C|$
-- statement:
--   Let $G=\langle g\rangle$ have prime order $p$ and let $(g,h,X,Y)$ not be a Diffie–Hellman tuple. Then every prover $P$, of unbounded power, makes the honest Chaum–Pedersen verifier accept with probability $$\Pr[\text{accept}]\le\frac1{|C|}.$$
-- source:
--   https://cryptology.city

import Definitions.hex_cd.hex_b3.Def_CityKW

open scoped ENNReal
open CryptologyCity

namespace CityKW


/-- **Chaum–Pedersen is sound.** If `(g, h, X, Y)` is not a Diffie–Hellman tuple, every prover
(of unbounded power) makes the honest verifier accept with probability at most `1/|C|`. -/
theorem cp_soundness {G : Type*} [Group G] [DecidableEq G] (g : G) (p : ℕ) [Fact p.Prime]
    (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p)) (hC : C.Nonempty) (h X Y : G)
    (hDH : ¬ IsDHTuple g h X Y p) {St : Type*} (P : CPProver G p St) :
    cpSoundGame g h X Y p C hC P true ≤ (C.card : ℝ≥0∞)⁻¹ := by sorry

end CityKW
