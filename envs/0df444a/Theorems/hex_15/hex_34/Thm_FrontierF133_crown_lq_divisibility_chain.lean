-- Prove2me | Theorems.hex_15.hex_34.Thm_FrontierF133_crown_lq_divisibility_chain
-- name    : FrontierF133.crown_lq_divisibility_chain
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:24:54.967404+00:00
-- url     : https://prove2.me/theorems/1534b701-289c-50a7-be10-0aca4f3a6217
-- title:
--   Crown lq divisibility chain: 1. Crown graph L/Q invariant-factor divisibility chain: (n - 2) | n*(n - 2) | n*(n - 1)*(n - 2)
-- statement:
--   1. Crown graph L/Q invariant-factor divisibility chain: (n - 2) | n*(n - 2) | n*(n - 1)*(n - 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF133.crown_lq_divisibility_chain` from `src/lean/CrownMobiusSNFCore.lean` (`ARR-2026-5AHR0YSZ4A8X88DZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Crown Graphs Across Adjacency, Laplacian, Signless Laplacian, and Distance Operators and of Mobius Ladders via Mod-6, Chebyshev, ", AIRR.SCIENCE record ARR-2026-5AHR0YSZ4A8X88DZ, https://airr.science/papers/ARR-2026-5AHR0YSZ4A8X88DZ/ (DOI: 10.5281/zenodo.24853553) â€” src/lean/CrownMobiusSNFCore.lean#L66-L71

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem FrontierF133.crown_lq_divisibility_chain (n : Nat) :
    (n - 2) ∣ (n * (n - 2)) ∧ (n * (n - 2)) ∣ (n * (n - 1) * (n - 2)) := by sorry
