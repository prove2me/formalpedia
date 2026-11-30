-- Prove2me | solution 1 for GlobalTheory.HL.FrameTri.linInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T08:13:45.773799+00:00
-- url     : https://prove2.me/submissions/77ea47d5-d0d3-408e-b648-667df8e17019

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_65.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameUnipotentUnitriangular
import Theorems.hex_4e.hex_d0.Thm_GlobalTheory_HL_FrameTri_hf_sum_left
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL MeasureTheory
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.FrameTri
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable {L : LocE F E} {r k : ℕ} (S : Frames L r k)
variable (g : Fin (r + 1) → S.V) (gs : Fin r → S.V) (t : Fˣ)
  (hg : ∀ a b, hf L S.Hm (g a) (g b) =
    if a = Fin.last r ∧ b = Fin.last r then -algebraMap F E t else 0)
  (hd : ∀ a j, hf L S.Hm (g a) (gs j) = if a = j.castSucc then 1 else 0)
include hg hd
namespace GlobalTheory.HL.FrameTri
theorem _root_.solution : LinearIndependent E g := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have key : ∀ y, ∑ a, c a * hf L S.Hm (g a) y = 0 := by
    intro y
    rw [← hf_sum_left, hc]; simp [hf]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have h := key (g (Fin.last r))
    simp only [hg, and_true, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    have hu : IsUnit (-algebraMap F E t) := (t.isUnit.map (algebraMap F E)).neg
    exact (hu.mul_left_eq_zero).1 h
  · have h := key (gs j)
    simpa [hd] using h
end GlobalTheory.HL.FrameTri
