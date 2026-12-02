-- Prove2me | solution 1 for Besicovitch.RadicalExpression.enclosure_sound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:15:11.093559+00:00
-- url     : https://prove2.me/submissions/20e0b023-d66b-4673-a2b1-60e921ca7715

module
public import Definitions.hex_29.hex_43.Def_Besicovitch_Certificates_RationalInterval
public import Mathlib.Analysis.Real.Sqrt
public import Definitions.hex_3f.hex_18.Def_Besicovitch_Certificates_RadicalInterval
public import Theorems.hex_2f.hex_4d.Thm_Besicovitch_RationalInterval_add_contains
public import Theorems.hex_d7.hex_1e.Thm_Besicovitch_RationalInterval_inv_contains
public import Theorems.hex_17.hex_c3.Thm_Besicovitch_RationalInterval_mul_contains
public import Theorems.hex_f3.hex_e0.Thm_Besicovitch_RationalInterval_neg_contains
public import Theorems.hex_67.hex_90.Thm_Besicovitch_RationalInterval_singleton_contains


set_option autoImplicit false
@[expose] public section
public section
open Set
open Besicovitch
open Besicovitch.RadicalExpression
namespace Besicovitch.RadicalExpression
theorem _root_.solution {n : ℕ} {f : RadicalExpression n}
    {X : Fin n → RationalInterval} {x : Fin n → ℝ}
    (hx : ∀ i, (X i).Contains (x i)) {I : RationalInterval} (hI : f.enclosure X = some I) :
    I.Contains (f.eval x) := by
  induction f generalizing I with
  | var i =>
      simp only [enclosure, Option.some.injEq] at hI
      subst I
      exact hx i
  | constant q =>
      simp only [enclosure, Option.some.injEq] at hI
      subst I
      exact RationalInterval.singleton_contains q
  | add f g hf hg =>
      simp only [enclosure] at hI
      cases hfI : f.enclosure X with
      | none => simp [hfI] at hI
      | some If =>
          cases hgI : g.enclosure X with
          | none => simp [hfI, hgI] at hI
          | some Ig =>
              simp [hfI, hgI] at hI
              subst I
              exact RationalInterval.add_contains (hf hfI) (hg hgI)
  | neg f hf =>
      simp only [enclosure] at hI
      cases hfI : f.enclosure X with
      | none => simp [hfI] at hI
      | some If =>
          simp [hfI] at hI
          subst I
          exact RationalInterval.neg_contains (hf hfI)
  | mul f g hf hg =>
      simp only [enclosure] at hI
      cases hfI : f.enclosure X with
      | none => simp [hfI] at hI
      | some If =>
          cases hgI : g.enclosure X with
          | none => simp [hfI, hgI] at hI
          | some Ig =>
              simp [hfI, hgI] at hI
              subst I
              exact RationalInterval.mul_contains (hf hfI) (hg hgI)
  | inv f hf =>
      simp only [enclosure] at hI
      cases hfI : f.enclosure X with
      | none => simp [hfI] at hI
      | some If =>
          rw [hfI] at hI
          dsimp at hI
          split at hI
          · rename_i h
            simp only [Option.some.injEq] at hI
            subst I
            exact RationalInterval.inv_contains (hf hfI) h
          · contradiction
  | sqrt f lower upper hf =>
      simp only [enclosure] at hI
      cases hfI : f.enclosure X with
      | none => simp [hfI] at hI
      | some If =>
          rw [hfI] at hI
          dsimp at hI
          split at hI
          · rename_i h
            simp only [Option.some.injEq] at hI
            subst I
            have hfx := hf hfI
            constructor
            · norm_num [RationalInterval.Contains] at hfx ⊢
              apply Real.le_sqrt_of_sq_le
              have hlower : (↑lower : ℝ) ^ 2 ≤ ↑If.lower := by
                norm_num [pow_two]
                exact_mod_cast h.2.2.2.1
              exact hlower.trans hfx.1
            · apply (Real.sqrt_le_iff).2
              constructor
              · exact_mod_cast h.2.1.trans h.2.2.1
              · norm_num [RationalInterval.Contains] at hfx ⊢
                have hupper : (↑If.upper : ℝ) ≤ (↑upper : ℝ) ^ 2 := by
                  norm_num [pow_two]
                  exact_mod_cast h.2.2.2.2
                exact hfx.2.trans hupper
          · contradiction
end Besicovitch.RadicalExpression
