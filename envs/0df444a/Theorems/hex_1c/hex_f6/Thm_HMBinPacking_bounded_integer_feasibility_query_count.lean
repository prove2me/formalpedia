-- Prove2me | Theorems.hex_1c.hex_f6.Thm_HMBinPacking_bounded_integer_feasibility_query_count
-- name    : HMBinPacking.bounded_integer_feasibility_query_count
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T14:53:10.326832+00:00
-- url     : https://prove2.me/theorems/1cf6a65a-ba03-51eb-a5fe-200d9be71884
-- title:
--   A dimension-uniform separation-query bound for bounded integer feasibility
-- statement:
--   For lattice points in the box of integer radius $U$ there is a query rule depending only on the current candidate set. Against any correct strong separation oracle it needs at most $2^n(n(\operatorname{size}(U)+1)+1)$ rejections and at most one acceptance. All queries have bit length at most $n(2\operatorname{size}(U)+5)$. The transcript either returns an integer point of the target or excludes every integer point. The statement bounds oracle queries and their lengths.
-- source:
--   Integer centerpoint approach to the oracle component of High-Multiplicity Bin Packing, Lemma 5. Basu and Oertel, Centerpoints: A Link Between Optimization and Convex Geometry (SIAM J. Optim. 2017).

import Mathlib
import Definitions.hex_d9.hex_3f.Def_HMBinPacking_Oracles
open HMBinPacking
open ExponomialAssortment.FPTAS (encodeRat)

namespace HMBinPacking

theorem bounded_integer_feasibility_query_count (n : ℕ) :
    ∃ choosePoint : Finset (Fin n → ℤ) → (Fin n → ℤ), ∀ (U : ℕ) (Q : Set (Fin n → ℝ)),
      (∀ x∈Q, ∀ i, |x i| ≤ (U:ℝ)) → ∀ O : List Bool → List Bool,
      (∀ y : Fin n → ℚ, IsSepAnswer Q y (O (encVec y))) →
      ∃ (t : ℕ) (A : ℕ → Finset (Fin n → ℤ)),
        A 0 = Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(U:ℤ)) (U:ℤ)) ∧
        t ≤ 2^n*(n*(U.size+1)+1) ∧
        (∀ j<t, let x := choosePoint (A j)
          let q := encVec (fun i => (x i : ℚ))
          x∈A j ∧ q.length≤n*(2*U.size+5) ∧
            ∃ (a : Fin n → ℚ) (b : ℚ), O q=false::(encVec a++encodeRat b) ∧
              (∀ z∈Q, ∑ i, (a i:ℝ)*z i ≤ (b:ℝ)) ∧ b < ∑ i, a i*(x i : ℚ) ∧
              A (j+1) = (A j).filter (fun u => ∑ i, a i*(u i : ℚ) ≤ b)) ∧
        ((A t=∅ ∧ ∀ x : Fin n → ℤ, zCast x ∉ Q) ∨
          (let x := choosePoint (A t)
           let q := encVec (fun i => (x i : ℚ))
           x∈A t ∧ q.length≤n*(2*U.size+5) ∧ O q=[true] ∧ zCast x∈Q)) := by sorry

end HMBinPacking
