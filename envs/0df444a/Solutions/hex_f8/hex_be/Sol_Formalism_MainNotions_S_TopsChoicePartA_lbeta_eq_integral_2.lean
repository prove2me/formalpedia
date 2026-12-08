-- Prove2me | solution 2 for Formalism.MainNotions.S.TopsChoicePartA.lbeta_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:34:01.495495+00:00
-- url     : https://prove2.me/submissions/1ab2f574-a467-494c-ad2e-370ca3fdf700

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_da.hex_f1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliarySlotStates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
open Formalism.QuantumDeterminants
attribute [instance] Lev.nWp Lev.iWp Lev.fWp Lev.nWq Lev.iWq Lev.fWq
theorem solution (L : Lev) (h : L.Haar) (F F' : L.GF) :
    lbeta L h F F' = ∫ x : Fin (L.r + 1) → ℂ, (((∏ a : Fin L.r, Complex.normSq (cOf x a))⁻¹ : ℝ) : ℂ) *
      Formalism.MainNotions.S.hsInner (L.B (lJ L h F) x) (L.B (lJ L h F') x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
