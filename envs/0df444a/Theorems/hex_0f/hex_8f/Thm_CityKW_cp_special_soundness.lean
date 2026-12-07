-- Prove2me | Theorems.hex_0f.hex_8f.Thm_CityKW_cp_special_soundness
-- name    : CityKW.cp_special_soundness
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:25:11.313252+00:00
-- url     : https://prove2.me/theorems/0f8f4c9d-b2a5-5345-9d0e-38e10abebaf8
-- title:
--   Chaum–Pedersen is special sound
-- statement:
--   Let $G=\langle g\rangle$ have prime order $p$. If $(u,v,e,s)$ and $(u,v,e',s')$ are accepting Chaum–Pedersen transcripts for the statement $(h,X,Y)$ with $e\ne e'$, then with $x=(s-s')(e-e')^{-1}$,$$X=g^x\quad\text{and}\quad Y=h^x.$$
-- source:
--   https://cryptology.city

import Definitions.hex_cd.hex_b3.Def_CityKW

open scoped ENNReal
open CryptologyCity

namespace CityKW


/-- **Chaum–Pedersen is special sound.** Two accepting transcripts `(u, v, e, s)`,
`(u, v, e', s')` for statement `(h, X, Y)` with `e ≠ e'` give the common discrete logarithm
`x = (s - s')(e - e')⁻¹`: `X = g^x` and `Y = h^x`. -/
theorem cp_special_soundness {G : Type*} [Group G] [DecidableEq G] (g : G) (p : ℕ)
    [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (h X Y u v : G) (e s e' s' : ZMod p)
    (h₁ : cpAccepts g h X Y u v e s = true) (h₂ : cpAccepts g h X Y u v e' s' = true)
    (hne : e ≠ e') :
    X = g ^ ((s - s') * (e - e')⁻¹).val ∧ Y = h ^ ((s - s') * (e - e')⁻¹).val := by sorry

end CityKW
