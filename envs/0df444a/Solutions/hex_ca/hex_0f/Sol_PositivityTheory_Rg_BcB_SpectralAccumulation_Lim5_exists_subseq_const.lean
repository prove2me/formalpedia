-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5.exists_subseq_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:03:41.565847+00:00
-- url     : https://prove2.me/submissions/4b743e61-d87c-4778-bd2f-de562530609f

import Definitions.hex_28.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_BlockTypes
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_c4.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_LengthTwistsOfStrip
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {N : ℕ}
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5
theorem _root_.solution {α : Type*} {S : Set α} (hS : S.Finite) (f : ℕ → α) (hf : ∀ k, f k ∈ S) :
    ∃ a ∈ S, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, f (ψ k) = a := by
  have : ∃ a ∈ S, ∃ᶠ k in atTop, f k = a := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ᶠ k in atTop, ∀ a ∈ S, f k ≠ a := by
      have := (hS.eventually_all (l := atTop) (p := fun a k => f k ≠ a)).2
      exact this fun a ha => hcon a ha
    obtain ⟨k, hk⟩ := hall.exists
    exact hk (f k) (hf k) rfl
  obtain ⟨a, ha, hfr⟩ := this
  obtain ⟨ψ, hψ, hψa⟩ := Filter.extraction_of_frequently_atTop hfr
  exact ⟨a, ha, ψ, hψ, hψa⟩
end PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5
