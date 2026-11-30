-- Prove2me | Theorems.hex_15.hex_3c.Thm_ContiguousCake597_Approximate_MEM_md_impl
-- name    : ContiguousCake597.Approximate.MEM.md_impl
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:20:59.421684+00:00
-- url     : https://prove2.me/theorems/153c0a21-f227-57f7-be2a-49eb8c019547
-- title:
--   Bit-level implementation of the Sperner path graph
-- statement:
--   There are polynomial-time maps $n_b$, $h_S$, $h_P$, $g$ with the following properties. For every valid binary-precision cake instance $s$ with $d+1$ agents, take $M=2^{2|s|+3}$, the owner labeling $\ell$, and field width $W=2|s|+4$:
--
--   1. Rooms are encoded injectively in $n_b(s)=1+W+2dW$ bits, never as $0^{n_b}$.
--   2. On encoded valid rooms, $h_S$ and $h_P$ compute the encoded successor and predecessor. When there is none they return the input; the exception is $R_0$, whose predecessor is $0^{n_b}$.
--   3. The dummy string $0^{n_b}$ has successor $R_0$ and predecessor itself.
--   4. Strings that encode no valid room are fixed by both maps.
--   5. On an encoded complete room, $g$ outputs the code of the allocation read off the room: the cut vector followed by the assignment.
--
--   These properties make the End-of-Line instance faithful to the Sperner path graph.
-- source:
--   Kawase–Roy–Sanpui, STOC 2027 #597, §2 (PPAD membership of Contiguous-EF, cited); construction after Deng–Qi–Saberi 2012 §3 and Su 1999

import Definitions.hex_10.hex_5e.Def_ContiguousCake597_Approximate_MEMDefs

namespace ContiguousCake597.Approximate.MEM
open Classical in
theorem md_impl : ∃ (nb : List Bool → ℕ) (hS hP g : List (Option (Bool ⊕ Bool)) → List Bool),
    CookPvsNP.PolyTimeComputable (fun s => List.replicate (nb s) true) ∧
    CookPvsNP.PolyTimeComputable hS ∧ CookPvsNP.PolyTimeComputable hP ∧
    CookPvsNP.PolyTimeComputable g ∧
    (∀ s, 1 ≤ nb s) ∧
    (∀ s x, x.length = nb s → (hS (pairEnc s x)).length = nb s ∧ (hP (pairEnc s x)).length = nb s) ∧
    ∀ s D p q d, ValidBin s D p q → ∀ hd : D.n = d + 1,
      let M := Mof s
      let lab := cakeLab (d := d) D M
      let W := Wof s
      nb s = nbits W d ∧
      -- encoded rooms
      (∀ R : Room d, R.Valid M lab →
        (encRoom W R).length = nb s ∧ encRoom W R ≠ List.replicate (nb s) false ∧
        hS (pairEnc s (encRoom W R)) = ((R.succ M lab).map (encRoom W)).getD (encRoom W R) ∧
        hP (pairEnc s (encRoom W R)) =
          ((R.pred M lab).map (encRoom W)).getD
            (if R = R0 d M then List.replicate (nb s) false else encRoom W R)) ∧
      (∀ R R' : Room d, R.Valid M lab → R'.Valid M lab → encRoom W R = encRoom W R' → R = R') ∧
      -- the dummy start node 0^nb
      hS (pairEnc s (List.replicate (nb s) false)) = encRoom W (R0 d M) ∧
      hP (pairEnc s (List.replicate (nb s) false)) = List.replicate (nb s) false ∧
      -- junk is isolated
      (∀ x, x.length = nb s → x ≠ List.replicate (nb s) false →
        (¬ ∃ R : Room d, R.Valid M lab ∧ x = encRoom W R) →
        hS (pairEnc s x) = x ∧ hP (pairEnc s x) = x) ∧
      -- decoding a complete room
      (∀ R : Room d, R.Complete M lab →
        g (pairEnc s (encRoom W R)) =
          CardinalMatching.encRatVec (D.n + 1) (fun j => roomCuts M R ⟨j.val, by have := j.isLt; omega⟩) ++
            (List.finRange D.n).flatMap fun i =>
              QAlgorithms.LocalHamiltonian.encBin (roomAssign D M R i.val)) := by
  sorry

end ContiguousCake597.Approximate.MEM
