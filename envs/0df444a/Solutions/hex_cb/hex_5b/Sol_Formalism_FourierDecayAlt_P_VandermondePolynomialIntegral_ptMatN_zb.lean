-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.ptMatN_zb
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:46:31.395817+00:00
-- url     : https://prove2.me/submissions/aed9bfbc-eacd-4430-a646-fa088ad5ad33

import Definitions.hex_4f.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerMatrixFirstLineZero
import Definitions.hex_5e.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerMatrixRightTranslate
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section

theorem ptEntry_append_aux (s : ℕ) (t : ℂ) : ∀ (h : Formalism.FourierDecayAlt.C.LPt) (a b : ℕ),
    Formalism.FourierDecayAlt.D.ptEntry (h ++ [(s, t)]) a b =
      if a < Formalism.FourierDecayAlt.D.ptSize h then
        (if b < Formalism.FourierDecayAlt.D.ptSize h then Formalism.FourierDecayAlt.D.ptEntry h a b else 0)
      else if Formalism.FourierDecayAlt.D.ptSize h ≤ b ∧ a < Formalism.FourierDecayAlt.D.ptSize h + s ∧
          b < Formalism.FourierDecayAlt.D.ptSize h + s ∧
          (a - Formalism.FourierDecayAlt.D.ptSize h) + (b - Formalism.FourierDecayAlt.D.ptSize h) + 1 = s then t else 0 := by
  intro h
  induction h with
  | nil =>
    intro a b
    simp [Formalism.FourierDecayAlt.D.ptEntry, Formalism.FourierDecayAlt.D.ptSize]
    split_ifs <;> first | rfl | (exfalso; omega)
  | cons x rest ih =>
    intro a b
    obtain ⟨s1, t1⟩ := x
    have hs : Formalism.FourierDecayAlt.D.ptSize ((s1, t1) :: rest) = s1 + Formalism.FourierDecayAlt.D.ptSize rest := by
      simp [Formalism.FourierDecayAlt.D.ptSize]
    rw [List.cons_append, Formalism.FourierDecayAlt.D.ptEntry, hs]
    simp only [ih, Formalism.FourierDecayAlt.D.ptEntry]
    split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega) | simp_all
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution (h : C.LPt) (s : ℕ) (t : ℂ) (n : ℕ) (hn : n = D.ptSize h + s) (a b : Fin n) :
    D.ptMatN (h ++ [(s, t)]) n a b = C3.Zb (D.ptSize h) s (D.ptMatN h (D.ptSize h)) t a.val b.val  := by
  subst hn
  rw [show D.ptMatN (h ++ [(s, t)]) (D.ptSize h + s) a b = D.ptEntry (h ++ [(s, t)]) a.val b.val from rfl,
    ptEntry_append_aux]
  have ha := a.isLt
  have hb := b.isLt
  unfold C3.Zb
  by_cases h1 : a.val < D.ptSize h
  · by_cases h2 : b.val < D.ptSize h
    · simp [h1, h2, D.ptMatN]
    · simp [h1, h2]
  · simp [h1]
    try (by_cases h2 : D.ptSize h ≤ b.val <;> simp [h2])

