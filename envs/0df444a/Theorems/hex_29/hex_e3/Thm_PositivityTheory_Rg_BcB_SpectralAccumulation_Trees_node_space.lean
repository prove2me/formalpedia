-- Prove2me | Theorems.hex_29.hex_e3.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Trees_node_space
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.Trees.node_space
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T10:08:25.702743+00:00
-- url     : https://prove2.me/theorems/29e3adf7-ab3a-5ea9-87d4-0a34d563c346
-- title:
--   Trees: node space
-- statement:
--   The Trees construction uses the node space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/TensorOperatorTrees/TensOpMaps.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/TensorOperatorTrees/TensOpMaps.lean#L15-L23

import Definitions.hex_05.hex_d9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TrStable
import Definitions.hex_37.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TensOpMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Trees
open PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap PositivityTheory.Rg.Rs.InducedTensorMap.Main PositivityTheory.Rg.Rs.ParabolicProjection
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r s : ℕ}

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.Trees.node_space (t₁ : Tr E r) (t₂ : Tr E s) :
    (Tr.node t₁ t₂).space =
      indSub (tw t₁.space ((s : ℂ) / 2)) (tw t₂.space (-(r : ℂ) / 2)) ⊓ finVec (cptRep E (r + s)) := by sorry
