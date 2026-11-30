-- Prove2me | Theorems.hex_32.hex_05.Thm_HMBinPacking_short_flat_separator_from_residue_answers
-- name    : HMBinPacking.short_flat_separator_from_residue_answers
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T13:56:59.404917+00:00
-- url     : https://prove2.me/theorems/3205e6b6-65a2-5c1f-9914-c5c05843f08b
-- title:
--   Polynomial length for the dense separator of the flat packing polytope
-- statement:
--   Fix a residue-oracle output exponent $e$. For every packing instance and rational query $y$, suppose each positive-height residue block admits a strong separation answer at its normalized query of length at most $(d+L+\ell_r)^e$, where $\ell_r$ is the normalized query length. Then $K_{\rm flat}$ has a strong separation answer at $y$ of length at most $(D+L+\ell)^c$ with a common exponent $c$. This covers violated counts, coordinate bounds, zero heights, empty residue polytopes and positive-height oracle cuts.
-- source:
--   Koana and Kumabe, High-Multiplicity Bin Packing is FPT, §3, Lemma 8. Quantitative certificate component for the registered binary encoding.

import Mathlib
import Definitions.hex_04.hex_93.Def_HMBinPacking_ILP
import Definitions.hex_85.hex_e4.Def_HMBinPacking_Encoding
import Definitions.hex_d9.hex_3f.Def_HMBinPacking_Oracles
open HMBinPacking

namespace HMBinPacking

theorem short_flat_separator_from_residue_answers (e : ℕ) :
    ∃ c : ℕ, ∀ (I : Instance) (y : Fin (D I) → ℚ),
      (∀ r : Fin I.d → Fin I.d,
        let t := y (finProdFinEquiv (Fin.last I.d,finFunctionFinEquiv r))
        let v := fun i : Fin I.d => y (finProdFinEquiv (Fin.castSucc i,finFunctionFinEquiv r)) / t
        0 < t → ∃ w, IsSepAnswer (Pr I r) v w ∧ w.length ≤ (I.d + inputLength I + (encVec v).length)^e) →
      ∃ w, IsSepAnswer (KFlat I) y w ∧ w.length ≤ (D I + inputLength I + (encVec y).length)^c := by sorry

end HMBinPacking
