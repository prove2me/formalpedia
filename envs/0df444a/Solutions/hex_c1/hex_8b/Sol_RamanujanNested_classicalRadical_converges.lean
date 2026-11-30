-- Prove2me | solution 1 for RamanujanNested.classicalRadical_converges
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:28:13.347162+00:00
-- url     : https://prove2.me/submissions/e46645c1-295c-4d27-8a8f-e56f0d8c4388

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Definitions.hex_bc.hex_ff.Def_RamanujanNested_IdentityChain
public import Mathlib
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Theorems.hex_ba.hex_c6.Thm_RamanujanNested_classicalCoeff_bounded
public import Theorems.hex_b9.hex_5d.Thm_RamanujanNested_truncRadical_monotone


set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {N : ℝ} (hN : 2 ≤ N) :
    ∃ L : ℝ, Tendsto (truncRadical (classicalCoeff N)) atTop (𝓝 L) ∧ L ≤ N := by
  have hnonneg : ∀ k, 0 ≤ classicalCoeff N k := fun k => by
    unfold classicalCoeff
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hmono : Monotone (truncRadical (classicalCoeff N)) :=
    truncRadical_monotone (classicalCoeff N) hnonneg
  have hbdd : BddAbove (Set.range (truncRadical (classicalCoeff N))) := by
    refine ⟨N, ?_⟩
    rintro x ⟨d, rfl⟩
    exact (classicalCoeff_bounded (by linarith) d).2
  refine ⟨⨆ i, truncRadical (classicalCoeff N) i, tendsto_atTop_ciSup hmono hbdd, ?_⟩
  apply ciSup_le
  intro d
  exact (classicalCoeff_bounded (by linarith) d).2
end RamanujanNested
