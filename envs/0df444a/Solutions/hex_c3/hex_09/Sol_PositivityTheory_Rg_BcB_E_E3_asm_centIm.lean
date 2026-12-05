-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.E.E3.asm.centIm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:47:11.949266+00:00
-- url     : https://prove2.me/submissions/991257a0-4ebb-4d97-83f1-9f47c5a45dc7

import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_e7.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_StableHulls_IsStableHull
import Theorems.hex_93.hex_c5.Thm_PositivityTheory_Rg_BcB_E_E3_asm_hull_eq_bot
import Theorems.hex_83.hex_ef.Thm_PositivityTheory_Rg_BcB_E_E3_asm_subset_hull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E.E3 PositivityTheory.Rg.BcB.E.E3.asm
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
theorem solution {N : ℕ} (hCE : CentEig) (hCR : CentRe) (S : Set (Sm E N)) (m : (E →+* ℂ) → Multiset ℂ)
    (hm : ∀ τ, HasInfCharGL (hull S) τ (m τ)) (hc : ∀ φ ∈ S, Continuous φ.1) (hl : ∀ φ ∈ S, Loc φ.1) :
    SpectralAccumulation.CentIm (hull S) := by
  obtain ⟨z, hz⟩ := hCE E N (hull S) m hm
  by_cases h0 : ∃ φ ∈ S, φ ≠ 0
  · obtain ⟨φ, hφ, hne⟩ := h0
    refine ⟨z, hCR E N φ.1 z (hc φ hφ) (fun h => hne (Subtype.ext h)) (hl φ hφ) (hz φ (subset_hull S hφ)), hz⟩
  · push Not at h0
    refine ⟨0, by simp, fun φ hφ t g => ?_⟩
    rw [hull_eq_bot h0, Submodule.mem_bot] at hφ
    subst hφ
    simp
