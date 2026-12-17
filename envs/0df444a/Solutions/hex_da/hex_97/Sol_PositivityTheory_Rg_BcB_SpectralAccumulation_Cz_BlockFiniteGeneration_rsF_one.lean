-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockFiniteGeneration.rsF_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:28:29.950483+00:00
-- url     : https://prove2.me/submissions/48e4205c-b2d2-4887-bc56-6b8af28951e3

import Definitions.hex_5e.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PBlocksFgC
import Definitions.hex_17.hex_c0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PBlocksFgD
import Theorems.hex_65.hex_0f.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockFiniteGeneration_rsF_yp
import Theorems.hex_65.hex_d8.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockFiniteGeneration_rt_one
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs GlobalTheory.SmGL
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockFiniteGeneration
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r s : ℕ}
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockFiniteGeneration
theorem _root_.solution (F : Sm E (r + s)) : ∀ ℓ ∈ BlockDerivatives.rsF r s F 1 1, ∃ m₁, ℓ = sl1 m₁ F := by
  intro ℓ hℓ
  obtain ⟨m₁, h⟩ := rsF_yp F 1 1 ℓ hℓ
  exact ⟨m₁, by rw [h, rt_one]⟩
end PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockFiniteGeneration
