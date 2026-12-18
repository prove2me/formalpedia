-- Prove2me | Theorems.hex_14.hex_d1.Thm_ProperEqExtensive_PPADRed_ratRound_polytime
-- name    : ProperEqExtensive.PPADRed.ratRound_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:26:25.402043+00:00
-- url     : https://prove2.me/theorems/14d1e1c2-8801-573f-be51-4f8d4cbfe094
-- title:
--   Rational rounding runs in polynomial time
-- statement:
--   Rational rounding is computable in polynomial time.
--
--   The input is a pair $(r, H)$ with $r \in \mathbb{Q}$ written in lowest terms and $H \in \mathbb{N}$ written in binary. The output is $\operatorname{ratRound}(r,H)$, the continued-fraction convergent of $r$ with denominator at most $H$ that is closest to $r$. The map
--
--   $$(r, H) \longmapsto \operatorname{ratRound}(r, H)$$
--
--   is computable by a multitape Turing machine in time polynomial in the bit length of the input.
--
--   Since $H$ is given in binary, it may be exponentially large in the input length. This is exactly what is needed to recover an exact rational point with exponentially large denominator bound from a nearby rational approximation, as in the extraction step of the PPAD membership proof.
--
--   **Formalization Note** The model is complexitylib's `Turing.MultiTapeTM.ComputableInPolyTime`. The input is encoded as a framed rational (`Encoding.encRat`) followed by the binary encoding of $H$; the output is encoded with `Encoding.encRat`.
-- source:
--   Standard: the Euclidean algorithm computes all continued-fraction convergents in polynomial time (cf. Grötschel–Lovász–Schrijver, Geometric Algorithms and Combinatorial Optimization, Sec. 5.1). Used for arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Theorem 5.7 (2), PPAD membership: exact limit point recovery.

import Mathlib
import Definitions.hex_df.hex_f7.Def_ProperEqExtensive_PPADRed_RatRound
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat

namespace ProperEqExtensive.PPADRed

theorem ratRound_polytime : Turing.MultiTapeTM.ComputableInPolyTime (fun p : ℚ × ℕ => ratRound p.1 p.2) (Turing.MultiTapeTM.encPair Encoding.encRat Turing.MultiTapeTM.encNat) Encoding.encRat := by sorry

end ProperEqExtensive.PPADRed
