-- Prove2me | Theorems.hex_45.hex_eb.Thm_PositivityTheory_Rg_BcB_F_Eig_HeckeFixedSubspaceSpan_fixSub_open
-- name    : PositivityTheory.Rg.BcB.F.Eig.HeckeFixedSubspaceSpan.fixSub_open
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:00:14.623309+00:00
-- url     : https://prove2.me/theorems/45eb1815-8187-5b75-8945-1cc8825acace
-- title:
--   Hecke Fixed Subspace Span: fix Sub open
-- statement:
--   The Hecke Fixed Subspace Span construction uses the fix Sub open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InertEigenvalues/HeckeSumP.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InertEigenvalues/HeckeSumP.lean#L31-L38

import Definitions.hex_19.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_EigInert
import Definitions.hex_8a.hex_ce.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertEigenvalues_HeckeSumP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.BCT
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Eig
open PositivityTheory.Rg.BcB.F.Eig.HeckeFixedSubspaceSpan
variable {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V]

theorem PositivityTheory.Rg.BcB.F.Eig.HeckeFixedSubspaceSpan.fixSub_open [TopologicalSpace H] (ρ : Representation ℂ H V)
    (hρ : ∀ v : V, IsOpen {g : H | ρ g v = v}) (P : Set V) (hP : P.Finite) :
    IsOpen (fixSub ρ P : Set H) := by sorry
