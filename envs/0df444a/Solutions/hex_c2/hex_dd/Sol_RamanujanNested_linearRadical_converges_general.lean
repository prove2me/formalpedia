-- Prove2me | solution 1 for RamanujanNested.linearRadical_converges_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:31:19.236064+00:00
-- url     : https://prove2.me/submissions/52e085ac-5009-489d-96c3-9d32c36aebb8

module
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Mathlib
public import Definitions.hex_b9.hex_62.Def_RamanujanNested_LinearChainGeneral
public import Theorems.hex_4b.hex_49.Thm_RamanujanNested_linearCoeff_bounded_general
public import Theorems.hex_b9.hex_5d.Thm_RamanujanNested_truncRadical_monotone


set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {m N : ℝ} (hm : 0 < m) (hN : 2 * m ≤ N) :
    ∃ L : ℝ, Tendsto (truncRadical (linearCoeff m N)) atTop (𝓝 L) ∧ L ≤ N + 1 := by
  have hnonneg : ∀ k, 0 ≤ linearCoeff m N k := fun k => by
    unfold linearCoeff
    have hk2 : (-2 : ℝ) ≤ (k : ℝ) - 2 := by
      have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
      linarith
    nlinarith [hk2]
  have hmono : Monotone (truncRadical (linearCoeff m N)) :=
    truncRadical_monotone (linearCoeff m N) hnonneg
  have hbdd : BddAbove (Set.range (truncRadical (linearCoeff m N))) := by
    refine ⟨N + 1, ?_⟩
    rintro x ⟨d, rfl⟩
    exact (linearCoeff_bounded_general hm hN d).2
  refine ⟨⨆ i, truncRadical (linearCoeff m N) i, tendsto_atTop_ciSup hmono hbdd, ?_⟩
  apply ciSup_le
  intro d
  exact (linearCoeff_bounded_general hm hN d).2
end RamanujanNested
