-- Prove2me | Theorems.hex_07.hex_11.Thm_CityBCS_fischlin_extract
-- name    : CityBCS.fischlin_extract
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:32:46.185892+00:00
-- url     : https://prove2.me/theorems/0711129f-a50b-5bba-87ee-5f66f3333fea
-- title:
--   Online extraction for the Fischlin transform
-- statement:
--   Let $S$ be a Σ-protocol with special soundness (via its extractor `ext`) and unique responses. In the Fischlin transform with $r$ repetitions, hash range $\{0,\dots,B-1\}$ and sum bound $S'$, a proof $(\vec a,\vec c,\vec z)$ for $x$ is accepted if every $(a_i,c_i,z_i)$ is accepting and $\sum_i H(x,\vec a,i,c_i,z_i)\le S'$, with $H$ uniformly random. The fixed online extractor `fischlinExt` scans the prover's queries followed by the proof's own $r$ points for two accepting points $(x,\vec a,i,c,z)$, $(x,\vec a,i,c',z')$ with $c\ne c'$ and applies `ext`. Every prover making at most $q$ queries outputs an accepted proof from which extraction fails with probability at most
--   $$\frac{(q+1)\binom{S'+r}{r}}{B^r}.$$
--
--   The explicit constant is this mission's conservative accounting, not copied from the source.
-- source:
--   M. Fischlin, Communication-Efficient Non-Interactive Proofs of Knowledge with Online Extractors, CRYPTO 2005, https://doi.org/10.1007/11535218_10 (Theorem 2, online extractor); parameters as in Y. Kondi, a. shelat, Improved Straight-Line Extraction in the Random Oracle Model with Applications to Signature Aggregation, ASIACRYPT 2022, https://eprint.iacr.org/2022/393

import Mathlib
import Definitions.hex_81.hex_7c.Def_CityBCS

namespace CityBCS

/-- **Online extraction for the Fischlin transform.** For a Σ-protocol with special
soundness and unique responses, `r` repetitions, hash range `Fin B` and sum bound `S'`,
every prover making at most `q` queries to a uniform `H` outputs an accepted proof from
which `fischlinExt` (reading only the prover's queries and the proof) fails to extract a
witness with probability at most `(q + 1)·C(S' + r, r)/Bʳ`. -/
theorem fischlin_extract {X Ch : Type} [Fintype X] [Fintype Ch] [DecidableEq X]
    [DecidableEq Ch] (S : SigmaP X Ch) [Fintype S.A] [Fintype S.Z] [DecidableEq S.A]
    [DecidableEq S.Z] (hss : S.SpecialSound) (hur : S.UniqueResp) (r B S' q : ℕ)
    (A : OAdv Unit (FQ S r) (Fin B) (X × FProof S r)) (hA : A.Bounded q) :
    advFischlin S S' A ≤ ((q : ℝ) + 1) * (Nat.choose (S' + r) r : ℝ) / (B : ℝ) ^ r := by
  sorry

end CityBCS
