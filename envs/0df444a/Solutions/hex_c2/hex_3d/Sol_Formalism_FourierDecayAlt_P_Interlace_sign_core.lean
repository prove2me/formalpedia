-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Interlace.sign_core
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T20:14:32.51505+00:00
-- url     : https://prove2.me/submissions/d7607398-9235-49ba-8c75-6515df7bab06

import Definitions.hex_43.hex_e9.Def_Formalism_HermitianCurvature_StatementI
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Theorems.hex_9c.hex_d0.Thm_Formalism_FourierDecayAlt_P_Interlace_interlaces_swap
import Theorems.hex_32.hex_16.Thm_Formalism_FourierDecayAlt_P_Interlace_antitone_on
import Theorems.hex_5c.hex_5b.Thm_Formalism_FourierDecayAlt_P_Interlace_u_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Interlace
open Finset Formalism.FourierDecayAlt.I
namespace Formalism.FourierDecayAlt.P.Interlace
theorem _root_.solution (k : ℕ) (u u' ρ : ℕ → ℝ) (l : ℕ) (Y : ℝ) (hl1 : 1 ≤ l) (hlk : l ≤ k)
    (h : Interlaces k u u' ρ) (hA : u l + 2 ≤ -Y ∧ -Y ≤ u' l - 2) (e : ℝ)
    (he : -1 ≤ e ∧ e ≤ 1) :
    0 < (-1 : ℝ) ^ (k - l) * xpoly k ρ (Y + e) := by
  have hu := antitone_on (u_step h)
  have hu' := antitone_on (u_step (interlaces_swap h))
  have hcard : (filter (fun i => ¬ i < l) (Icc 1 (k - 1))).card = k - l := by
    have : filter (fun i => ¬ i < l) (Icc 1 (k - 1)) = Icc l (k - 1) := by
      ext i; simp only [mem_filter, mem_Icc]; omega
    rw [this, Nat.card_Icc]; omega
  have key : (-1 : ℝ) ^ (k - l) * xpoly k ρ (Y + e) =
      ∏ i ∈ Icc 1 (k - 1), ((if i < l then (1 : ℝ) else -1) * (Y + e + ρ i)) := by
    rw [prod_mul_distrib, prod_ite, prod_const_one, one_mul, prod_const, hcard]
    rfl
  rw [key]
  apply prod_pos
  intro i hi
  have hi' := mem_Icc.1 hi
  obtain ⟨a, b, c, d⟩ := h i hi
  split_ifs with hil
  · have := hu' (i + 1) l (by omega) (by omega) hlk
    rw [one_mul]; linarith
  · have := hu l i hl1 (by omega) (by omega)
    rw [neg_one_mul]; linarith
end Formalism.FourierDecayAlt.P.Interlace
