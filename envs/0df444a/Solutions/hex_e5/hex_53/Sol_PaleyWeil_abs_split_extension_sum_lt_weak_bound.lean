-- Prove2me | solution 1 for PaleyWeil.abs_split_extension_sum_lt_weak_bound
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:33:00.420135+00:00
-- url     : https://prove2.me/submissions/cd36d9bb-5e7f-4f15-8594-2435fb101177

import Theorems.hex_10.hex_da.Thm_PaleyWeil_abs_splitCharacterSum_le
import Definitions.hex_7c.hex_76.Def_Sensitivity214439_Phase0_RiemannHypothesisCurves_SplitEvenReduction
import Mathlib
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Tactic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Finset
end Finset
namespace PaleyWeil
end PaleyWeil
namespace Polynomial
end Polynomial


open Polynomial Finset
open PaleyWeil


theorem _root_.solution {K L : Type*} [Field K] [Field L]
    [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L] [Algebra K L]
    (hL : ringChar L ≠ 2) (s : Finset K) (hs3 : 3 ≤ s.card)
    (hq : 6 * s.card < Fintype.card L) :
    |((∑ x : L, quadraticChar L (∏ a ∈ s, (x - algebraMap K L a)) : ℤ) : ℝ)| <
      5 * (s.card : ℝ) * Real.sqrt (Fintype.card L)  := by
  classical
  set t : Finset L := s.image (algebraMap K L) with ht
  have htc : t.card = s.card := Finset.card_image_of_injective _ (algebraMap K L).injective
  have hsum : ∑ x : L, quadraticChar L (∏ a ∈ s, (x - algebraMap K L a)) = PaleyWeil.splitCharacterSum t := by
    unfold PaleyWeil.splitCharacterSum
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [ht, Finset.prod_image (fun a _ b _ h => (algebraMap K L).injective h)]
  have B := PaleyWeil.abs_splitCharacterSum_le (K := L) hL t (by omega) (by omega)
  rw [htc] at B
  rw [hsum]
  have hpos : 0 < Real.sqrt (Fintype.card L) := by
    apply Real.sqrt_pos.2; exact_mod_cast Fintype.card_pos
  refine lt_of_le_of_lt B (mul_lt_mul_of_pos_right ?_ hpos)
  have h1 : ((s.card - 1 : ℕ) : ℝ) ≤ s.card := by exact_mod_cast Nat.sub_le _ _
  have h2 : (3:ℝ) ≤ s.card := by exact_mod_cast hs3
  linarith


