-- Prove2me | Theorems.hex_36.hex_bf.Thm_CityIndiff_rss_storage
-- name    : CityIndiff.rss_storage
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:50.788646+00:00
-- url     : https://prove2.me/theorems/36bf4a9c-dae1-5fc3-b3ac-a10139fa09c7
-- title:
--   Composition fails for multi-stage games: storage auditing
-- statement:
--   For finite $S,B$, $k\in\mathbb N$, $iv\in S$, with fixed-length MD on $k+1$ blocks: (1) the block encoding is prefix-free; (2) for every compression function, one call on the stored chaining value of the file and the challenge $c$ equals $\mathrm{MD}(\mathrm{file}\|c)$; (3) storing makes $\le k$ calls and (4) responding $\le1$; (5) in the random-oracle model, every two-stage adversary whose state takes $|St|$ values and whose response stage makes at most $q$ queries passes every challenge $c\in B$ with probability at most
--   $$\frac{q\,|B|\,|St|}{|B|^k}+\frac{|St|}{|S|^{|B|}}.$$
--
--   Note: RSS11 uses one random challenge; requiring all challenges keeps the random-oracle bound tractable and still exhibits the separation, since the real adversary passes every challenge.
-- source:
--   T. Ristenpart, H. Shacham, T. Shrimpton, Careful with composition: limitations of the indifferentiability framework, EUROCRYPT 2011, https://eprint.iacr.org/2011/339 (hash-based storage auditing; here the random-oracle adversary must pass every challenge, see the note)

import Mathlib
import Definitions.hex_36.hex_bf.Def_CityIndiff

open CityIndiff

/-- **Composition fails for multi-stage games (Ristenpart–Shacham–Shrimpton 2011).**
Hash-based storage auditing with fixed-length MD `H(file ‖ c)` on `k + 1` blocks
(a prefix-free padding): the real adversary that stores one chaining value passes every
challenge for every compression function, with `k` and `1` compression calls; but in the
random-oracle model every two-stage adversary whose state has `|St|` values and whose
response stage makes at most `q` queries passes every challenge with probability at most
`q·|B|·|St|/|B|^k + |St|/|S|^|B|`. -/
theorem CityIndiff.rss_storage {S B : Type} [Fintype S] [DecidableEq S] [Fintype B]
    [DecidableEq B] (k : ℕ) (iv : S) :
    PrefixFree (fun m : Fin (k + 1) → B => List.ofFn m) ∧
    (∀ (f : S × B → S) (file : Fin k → B) (c : B),
      (rssRespond ((rssStore iv file).eval f) c).eval f = (fixedMD iv (fileMsg file c)).eval f) ∧
    (∀ file : Fin k → B, (rssStore (B := B) iv file).depthLE k) ∧
    (∀ (st : S) (c : B), (rssRespond st c).depthLE 1) ∧
    ∀ (St : Type) [Fintype St] (q : ℕ) (Bd : StorageAdv k B S St),
      (∀ ω st c, (Bd.respond ω st c).depthLE q) →
      advStorageRO Bd ≤ (q * Fintype.card B * Fintype.card St : ℝ) / (Fintype.card B : ℝ) ^ k +
        (Fintype.card St : ℝ) / (Fintype.card S : ℝ) ^ Fintype.card B := by sorry
