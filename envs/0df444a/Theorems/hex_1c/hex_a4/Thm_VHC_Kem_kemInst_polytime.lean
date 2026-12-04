-- Prove2me | Theorems.hex_1c.hex_a4.Thm_VHC_Kem_kemInst_polytime
-- name    : VHC.Kem.kemInst_polytime
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T20:50:39.988166+00:00
-- url     : https://prove2.me/theorems/1ca4b588-02f9-5047-8a8f-6522997ecda7
-- title:
--   The Kemeny-CCAC construction is polynomial-time on codes
-- statement:
--   There is a function $f$ on strings over `VHC.Sym` that is polynomial-time computable in Cook's model (`CookPvsNP.PolyTimeComputable`), with $f(\mathrm{code}(x)) = \mathrm{code}(\texttt{kemInst}(x))$ for every Vertex-Cover-Member-Add instance $x$ and $f(s) = \varepsilon$ for every string $s$ that codes no instance.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover, Narváez, Very Hard Electoral Control Problems, AAAI 2019, https://arxiv.org/abs/1811.05438, Appendix, Proof of Theorem 6 (Kemeny-CCAC is Σ2p-complete); McGarvey 1953; Hemaspaandra–Spakowski–Vogel 2005, Lemmas 4.2 and 4.8

import Definitions.hex_c4.hex_3d.Def_VHC_KemCCAC

namespace VHC.Kem

/-- The construction is computable in polynomial time on codes: some polynomial-time `f` maps
the code of every Vertex-Cover-Member-Add instance `x` to the code of `kemInst x`, and every
string that codes no instance to the empty string. -/
theorem kemInst_polytime :
    ∃ f : List Sym → List Sym, CookPvsNP.PolyTimeComputable f ∧
      (∀ x : List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ, f (Code.code x) = Code.code (kemInst x)) ∧
      ∀ s : List Sym, (∀ x : List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ, s ≠ Code.code x) →
        f s = [] := by sorry

end VHC.Kem
