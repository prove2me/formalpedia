-- Prove2me | Theorems.hex_32.hex_71.Thm_GlobalTheory_CompanionTheory_TensHkSum_hkE_eq_sum
-- name    : GlobalTheory.CompanionTheory.TensHkSum.hkE_eq_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:39:00.743462+00:00
-- url     : https://prove2.me/theorems/3271e32b-6043-5a2d-a61b-c3a1e935aa19
-- title:
--   Tens Hk Sum: hk E eq sum
-- statement:
--   The Tens Hk Sum construction uses the hk E eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorHecke.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorHecke.lean#L19-L28

import Mathlib
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
import Definitions.hex_81.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorHecke
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.CuspRep
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensHkSum
open PositivityTheory.Rg.BcB.F.Tail.PExp
variable {G H V W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.CompanionTheory.TensHkSum.hkE_eq_sum (ρ : Representation ℂ G V) (K : Subgroup G) (f : G → ℂ)
    (hs : {q : G ⧸ K | f q.out ≠ 0}.Finite) :
    hkE ρ K f = ∑ q ∈ hs.toFinset, f q.out • ρ q.out := by sorry
