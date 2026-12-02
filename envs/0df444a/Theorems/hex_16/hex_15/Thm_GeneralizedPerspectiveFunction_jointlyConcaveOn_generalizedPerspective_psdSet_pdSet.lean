-- Prove2me | Theorems.hex_16.hex_15.Thm_GeneralizedPerspectiveFunction_jointlyConcaveOn_generalizedPerspective_psdSet_pdSet
-- name    : GeneralizedPerspectiveFunction.jointlyConcaveOn_generalizedPerspective_psdSet_pdSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:34:24.576762+00:00
-- url     : https://prove2.me/theorems/16157c96-67d6-551e-ac46-eb99e771847c
-- title:
--   Generalized Perspective Function: jointly Concave On generalized Perspective psd Set pd Set
-- statement:
--   Restricted localized forward form of Corollary 2.6 on the positive cone.
--
--   Source: A. Ebadian, I. Nikoufar, M. Eshaghi Gordji, "Perspectives of matrix convex functions",
--   PNAS 108(18) (2011), 7313--7314, Corollary 2.6. The forward direction of the original proposition is
--   localized to psdSet × pdSet.
--   The condition at the origin follows the correction source given separately. Correction source:
--   Nikoufar (2016), Theorem 1(i) (the corrected version with $f(0)\geq 0$).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/GeneralizedPerspectiveFunction.lean#L482-L503
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/GeneralizedPerspectiveFunction.lean#L482-L503

import Definitions.hex_96.hex_17.Def_Quantum_TraceInequality_JensenOperatorInequality
import Definitions.hex_31.hex_ac.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction
set_option autoImplicit true
open GeneralizedPerspectiveFunction
universe u
open LownerHeinzTheorem
open JensenOperatorInequality
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [Nontrivial ℋ]

theorem GeneralizedPerspectiveFunction.jointlyConcaveOn_generalizedPerspective_psdSet_pdSet
    {f h : ℝ → ℝ}
    (hfconc : OperatorConcaveOnAll.{u} (Set.Ici (0 : ℝ)) f)
    (hfcont : ContinuousOn f (Set.Ici (0 : ℝ)))
    (hf0 : 0 ≤ f 0)
    (hconc : OperatorConcaveOn (ℋ := ℋ) (Set.Ioi (0 : ℝ)) h)
    (hcont : ContinuousOn h (Set.Ioi (0 : ℝ)))
    (hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < h x) :
    JointlyConcaveOn (psdSet (ℋ := ℋ)) pdSet (fun A B ↦ (f Δ h) A B) := by sorry
