-- Prove2me | Theorems.hex_13.hex_c1.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_KTypeSlices_main_ind
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.KTypeSlices.main_ind
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:22:00.346091+00:00
-- url     : https://prove2.me/theorems/13c17e52-1866-5d2d-a4e5-d8a511c62a84
-- title:
--   KType Slices: main ind
-- statement:
--   The KType Slices construction uses the main ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PTypes.lean#L22-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PTypes.lean#L22-L124

import Definitions.hex_d9.hex_99.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PTypesW
import Definitions.hex_24.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PTypesK
import Definitions.hex_ec.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PTypes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.KTypeSlices
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open ParabolicProjection

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.KTypeSlices.main_ind {N : ℕ} (K : Subgroup (GL (Fin N) (Af E))) (hK : IsOpen (K : Set (GL (Fin N) (Af E))))
    (W : Submodule ℂ (Kinf E N → ℂ)) {n : ℕ} (t : SpectralAccumulation.Tr E n) : n ≤ N → ∀ f ∈ t.space, f ≠ 0 →
      SpectralAccumulation.TypeB (Kf N K n) (Wf N W n) f →
      t.AllLeaves (fun M V => ∃ K' ∈ ({Kf N K M} : Set (Subgroup (GL (Fin M) (Af E)))),
        ∃ W' ∈ ({Wf N W M} : Set (Submodule ℂ (Kinf E M → ℂ))), SpectralAccumulation.HasType K' W' V) := by sorry
