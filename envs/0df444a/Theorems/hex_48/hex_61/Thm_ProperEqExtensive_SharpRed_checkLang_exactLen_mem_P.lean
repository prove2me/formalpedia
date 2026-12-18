-- Prove2me | Theorems.hex_48.hex_61.Thm_ProperEqExtensive_SharpRed_checkLang_exactLen_mem_P
-- name    : ProperEqExtensive.SharpRed.checkLang_exactLen_mem_P
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:17:05.011175+00:00
-- url     : https://prove2.me/theorems/486143e4-e119-5651-8f66-8a4da28802de
-- title:
--   Restricting a P checking relation to witnesses of exact polynomial length
-- statement:
--   Let $R \subseteq \Sigma^* \times \Sigma_1^*$ be a checking relation whose language $L_R = \{w\#y : R(w,y)\}$ is in P (one-tape Turing machines), and let $k \in \mathbb N$. Then the restricted relation
--
--   $$
--   R'(w,y) \iff R(w,y) \wedge |y| = |w|^k + k
--   $$
--
--   also has its checking language in P.
--
--   This lets a counting function defined by witnesses of one exact length be expressed by witnesses of bounded length.
-- source:
--   Cook, The P versus NP problem (Clay), §1 (checking relations); used in the proof of Theorem 3.2 of arXiv:2602.10096v1, p. 8

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs

namespace ProperEqExtensive.SharpRed

/-- Restricting a polynomial-time checking relation to witnesses of length exactly
`|x|^k + k` keeps its checking language in `P` (one-tape machines of `CookPvsNP`). -/
theorem checkLang_exactLen_mem_P {Sym Sym₁ : Type} [Fintype Sym] [Fintype Sym₁]
    (R : List Sym → List Sym₁ → Prop) (k : ℕ)
    (hR : CookPvsNP.checkLang R ∈ CookPvsNP.P (Option (Sym ⊕ Sym₁))) :
    CookPvsNP.checkLang (fun x y => R x y ∧ y.length = x.length ^ k + k) ∈
      CookPvsNP.P (Option (Sym ⊕ Sym₁)) := by sorry

end ProperEqExtensive.SharpRed
