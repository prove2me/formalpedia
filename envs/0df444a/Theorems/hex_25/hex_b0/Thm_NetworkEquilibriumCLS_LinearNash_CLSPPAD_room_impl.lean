-- Prove2me | Theorems.hex_25.hex_b0.Thm_NetworkEquilibriumCLS_LinearNash_CLSPPAD_room_impl
-- name    : NetworkEquilibriumCLS.LinearNash.CLSPPAD.room_impl
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:59:44.77336+00:00
-- url     : https://prove2.me/theorems/25b0e14f-6cee-5d26-bdde-eb8c9e93fccf
-- title:
--   CLS $\subseteq$ PPAD: polynomial-time Sperner path-following circuits
-- statement:
--   **Polynomial-time implementation of Sperner path following for CLS.** Let $s$ be any binary string, $M=2^{2|s|+3}$, $W=2|s|+4$, and let $\mathrm{lab}_s$ be the Sperner labelling of the order simplex $\Delta_M=\{y\in\mathbb{N}^3: y_0\le y_1\le y_2\le M\}$ defined from the circuit coded by $s$ (`labCLS`). Rooms are the simplices of Kuhn's triangulation of $\Delta_M$ explored by the standard level-by-level path-following argument (a room of level $k$ is a $k$-dimensional Kuhn simplex; it is *valid* if its vertices lie in $\Delta_M$ and carry all labels $0,\dots,k-1$, and *complete* if it has level $3$ and carries all four labels). A room is coded in $\mathrm{nbits}(W,3)=1+7W$ bits.
--
--   There are polynomial-time computable maps $h_S$, $h_P$ (successor and predecessor) and $g$ (decoder), and a polynomial-time bit length $n_b(s)=1+7W$, such that for every $s$:
--
--   1. $h_S$ and $h_P$ preserve length $n_b(s)$;
--   2. on the code of a valid room $R$, $h_S$ returns the code of the successor of $R$ on the Sperner path (or $R$ itself if it has none) and $h_P$ returns the code of its predecessor (or the all-zero string for the start room $R_0$, or $R$ itself); codes of valid rooms are distinct and non-zero;
--   3. the all-zero string is mapped by $h_S$ to the code of the start room $R_0$ and by $h_P$ to itself;
--   4. every other string of length $n_b(s)$ is a fixed point of both maps;
--   5. on the code of a complete room with vertices $v_0,\dots,v_3$, the decoder returns `ansCLS`$(s,(v_0,\dots,v_3))$.
--
--   This is the End-of-Line instance in the proof that CLS $\subseteq$ PPAD: the start of the line is the all-zero string, and every other end of a line is a complete (fully labelled) room.
--
--   **Formalization Note** Polynomial time is `CookPvsNP.PolyTimeComputable` on inputs of the form `pairEnc s x`; rooms, successor and predecessor are those of the platform definition `ContiguousCake597_Approximate_MEMDefs` with $d=3$.
-- source:
--   Daskalakis–Papadimitriou, Continuous Local Search, SODA 2011, https://doi.org/10.1137/1.9781611973082.62, Section 2 (Theorem: CLS ⊆ PPAD, via Brouwer/Sperner on a fine triangulation); Papadimitriou 1994, On the complexity of the parity argument and other inefficient proofs of existence, JCSS 48(3), Section 3 (Sperner/Brouwer in PPAD, path following on Kuhn's triangulation); Fearnley–Goldberg–Hollender–Savani 2022, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, arXiv:2011.01929, Definition 4 (3D-Continuous-Localopt).

import Definitions.hex_a7.hex_d5.Def_NetworkEquilibriumCLS_LinearNash_CLSPPAD
open ContiguousCake597.Approximate.MEM

namespace NetworkEquilibriumCLS.LinearNash.CLSPPAD

open Classical in
theorem room_impl : ∃ (nb : List Bool → ℕ) (hS hP g : List (Option (Bool ⊕ Bool)) → List Bool),
    CookPvsNP.PolyTimeComputable (fun s => List.replicate (nb s) true) ∧
    CookPvsNP.PolyTimeComputable hS ∧ CookPvsNP.PolyTimeComputable hP ∧
    CookPvsNP.PolyTimeComputable g ∧
    (∀ s, 1 ≤ nb s) ∧
    (∀ s x, x.length = nb s → (hS (pairEnc s x)).length = nb s ∧ (hP (pairEnc s x)).length = nb s) ∧
    ∀ s : List Bool,
      let M := Mof s
      let lab := fun y : Fin 3 → ℕ => labCLS s ((List.finRange 3).map y)
      let W := Wof s
      nb s = nbits W 3 ∧
      (∀ R : Room 3, R.Valid M lab →
        (encRoom W R).length = nb s ∧ encRoom W R ≠ List.replicate (nb s) false ∧
        hS (pairEnc s (encRoom W R)) = ((R.succ M lab).map (encRoom W)).getD (encRoom W R) ∧
        hP (pairEnc s (encRoom W R)) =
          ((R.pred M lab).map (encRoom W)).getD
            (if R = R0 3 M then List.replicate (nb s) false else encRoom W R)) ∧
      (∀ R R' : Room 3, R.Valid M lab → R'.Valid M lab → encRoom W R = encRoom W R' → R = R') ∧
      hS (pairEnc s (List.replicate (nb s) false)) = encRoom W (R0 3 M) ∧
      hP (pairEnc s (List.replicate (nb s) false)) = List.replicate (nb s) false ∧
      (∀ x, x.length = nb s → x ≠ List.replicate (nb s) false →
        (¬ ∃ R : Room 3, R.Valid M lab ∧ x = encRoom W R) →
        hS (pairEnc s x) = x ∧ hP (pairEnc s x) = x) ∧
      (∀ R : Room 3, R.Complete M lab →
        g (pairEnc s (encRoom W R)) =
          ansCLS s ((List.range 4).map fun j => (List.finRange 3).map (R.vert j))) := by sorry

end NetworkEquilibriumCLS.LinearNash.CLSPPAD
