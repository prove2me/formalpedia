-- Prove2me | solution 1 for LateralTheory.E.LeafKunEmptyPf.chains_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:02:33.241472+00:00
-- url     : https://prove2.me/submissions/21e3214f-2554-42c9-9533-854400ddbc02

import Definitions.hex_0f.hex_0a.Def_Development_EtaleCohomology_EtaleSheaves_LeafKunGlobalCut
import Definitions.hex_f3.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafKunEmptyPf
import Theorems.hex_7f.hex_71.Thm_LateralTheory_E_LeafKunEmptyPf_free_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafKunEmptyPf
variable {R : Type} [CommRing R]
namespace LateralTheory.E.LeafKunEmptyPf
theorem _root_.solution (Z : Scheme.{0}) [IsEmpty Z] (p : ℤ) : IsZero (((chains R).obj (sch.obj Z)).X p) := by
  by_cases h : ∃ j : ℕ, ComplexShape.embeddingDownNat.f j = p
  · obtain ⟨j, hj⟩ := h
    have hz : IsZero (((chainsN R).obj (sch.obj Z)).X j) := free_zero (R := R) Z
    exact hz.of_iso (HomologicalComplex.extendXIso ((chainsN R).obj (sch.obj Z)) ComplexShape.embeddingDownNat hj)
  · push Not at h
    exact HomologicalComplex.isZero_extend_X ((chainsN R).obj (sch.obj Z)) ComplexShape.embeddingDownNat p h
end LateralTheory.E.LeafKunEmptyPf
