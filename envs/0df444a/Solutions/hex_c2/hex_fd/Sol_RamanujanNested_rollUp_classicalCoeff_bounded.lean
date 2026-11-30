-- Prove2me | solution 1 for RamanujanNested.rollUp_classicalCoeff_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:54:58.817224+00:00
-- url     : https://prove2.me/submissions/a8de6e7a-e962-4fbc-831d-ef3a89303721

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Definitions.hex_bc.hex_ff.Def_RamanujanNested_IdentityChain
public import Mathlib
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Theorems.hex_bc.hex_36.Thm_RamanujanNested_rollUp_succ


set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution :
    ∀ (d : ℕ) (N T : ℝ), 1 ≤ N → 0 ≤ T → T ≤ N →
      0 ≤ rollUp (classicalCoeff N) T d ∧ rollUp (classicalCoeff N) T d ≤ N := by
  intro d
  induction d with
  | zero =>
    intro N T _ hT0 hTN
    exact ⟨hT0, hTN⟩
  | succ n ih =>
    intro N T hN hT0 hTN
    have hN1 : 1 ≤ N + 1 := by linarith
    have hTN1 : T ≤ N + 1 := by linarith
    obtain ⟨_, hhi⟩ := ih (N + 1) T hN1 hT0 hTN1
    have hshift : (fun k => classicalCoeff N (k + 1)) = classicalCoeff (N + 1) := by
      funext k
      unfold classicalCoeff
      push_cast
      ring
    have ha1 : classicalCoeff N 1 = N - 1 := by
      unfold classicalCoeff
      push_cast
      ring
    have ha1_nonneg : 0 ≤ classicalCoeff N 1 := by rw [ha1]; linarith
    rw [rollUp_succ, hshift]
    have hradicand_le :
        1 + classicalCoeff N 1 * rollUp (classicalCoeff (N + 1)) T n ≤ N ^ 2 := by
      rw [ha1]
      have hmul : (N - 1) * rollUp (classicalCoeff (N + 1)) T n ≤ (N - 1) * (N + 1) :=
        mul_le_mul_of_nonneg_left hhi (by linarith)
      nlinarith [hmul]
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    calc Real.sqrt (1 + classicalCoeff N 1 * rollUp (classicalCoeff (N + 1)) T n)
        ≤ Real.sqrt (N ^ 2) := Real.sqrt_le_sqrt hradicand_le
      _ = N := Real.sqrt_sq (by linarith)
end RamanujanNested
