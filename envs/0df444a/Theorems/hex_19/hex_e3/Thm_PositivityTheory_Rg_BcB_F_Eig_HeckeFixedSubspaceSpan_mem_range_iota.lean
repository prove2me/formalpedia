-- Prove2me | Theorems.hex_19.hex_e3.Thm_PositivityTheory_Rg_BcB_F_Eig_HeckeFixedSubspaceSpan_mem_range_iota
-- name    : PositivityTheory.Rg.BcB.F.Eig.HeckeFixedSubspaceSpan.mem_range_iota
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:00:37.707822+00:00
-- url     : https://prove2.me/theorems/19e39f39-7e4a-5638-9598-5c8cd1221840
-- title:
--   Hecke Fixed Subspace Span: mem range iota
-- statement:
--   The Hecke Fixed Subspace Span construction uses the mem range iota property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InertEigenvalues/HeckeSumP.lean#L148-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InertEigenvalues/HeckeSumP.lean#L148-L161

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
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem PositivityTheory.Rg.BcB.F.Eig.HeckeFixedSubspaceSpan.mem_range_iota (J : Subgroup G) (t : G) (q : G ⧸ J)
    (h : ∃ x ∈ J, ∃ z ∈ J, q.out = x * t * z) : ∃ r, iota J t r = q := by sorry
