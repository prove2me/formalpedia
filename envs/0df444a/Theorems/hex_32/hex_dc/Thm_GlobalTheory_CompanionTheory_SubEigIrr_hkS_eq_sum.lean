-- Prove2me | Theorems.hex_32.hex_dc.Thm_GlobalTheory_CompanionTheory_SubEigIrr_hkS_eq_sum
-- name    : GlobalTheory.CompanionTheory.SubEigIrr.hkS_eq_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:47:05.43237+00:00
-- url     : https://prove2.me/theorems/32dcebe7-a6ef-5da7-b61c-213c0b283d26
-- title:
--   Sub Eig Irr: hk S eq sum
-- statement:
--   The Sub Eig Irr construction uses the hk S eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubEigenTailHecke.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubEigenTailHecke.lean#L20-L27

import Mathlib
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
import Definitions.hex_e7.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientOfEigencharacter
import Definitions.hex_67.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubEigenTailHecke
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.CuspRep PositivityTheory.Rg.BcB.F.Tail.PExp GlobalTheory.CompanionTheory.SubEig
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SubEigIrr

theorem GlobalTheory.CompanionTheory.SubEigIrr.hkS_eq_sum {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (K : Subgroup G) (f : G → ℂ) (hf : {q : G ⧸ K | f q.out ≠ 0}.Finite) (v : V) :
    hkS ρ K f v = ∑ q ∈ hf.toFinset, f q.out • ρ q.out v := by sorry
