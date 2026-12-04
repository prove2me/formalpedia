-- Prove2me | Theorems.hex_15.hex_b1.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_dosetInd_mem_hecke
-- name    : CompanionTheory.D.Upq.DoubleCosetLemmas.dosetInd_mem_hecke
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:57:05.852299+00:00
-- url     : https://prove2.me/theorems/15b1dea7-637b-5fbf-8f0b-d2c638dba2a7
-- title:
--   Double Coset Lemmas: doset Ind mem hecke
-- statement:
--   The Double Coset Lemmas construction uses the doset Ind mem hecke property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/DosetIndMemHecke.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/DosetIndMemHecke.lean#L8-L23

import Definitions.hex_92.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_TwistedFlags_BlockDoubleCosetFunctionsExist
import Definitions.hex_ff.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeDeterminesSphericalHeckeCharacterGL
import Definitions.hex_19.hex_f1.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_DosetIndMemHecke
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val

theorem CompanionTheory.D.Upq.DoubleCosetLemmas.dosetInd_mem_hecke {G : Type} [Group G] (K : Subgroup G) (m : G) :
    dosetInd ℂ K m ∈ Hecke ℂ K := by sorry
