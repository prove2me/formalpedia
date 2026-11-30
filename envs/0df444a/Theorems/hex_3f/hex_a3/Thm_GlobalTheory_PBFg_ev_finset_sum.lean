-- Prove2me | Theorems.hex_3f.hex_a3.Thm_GlobalTheory_PBFg_ev_finset_sum
-- name    : GlobalTheory.PBFg.ev_finset_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T01:29:21.067502+00:00
-- url     : https://prove2.me/theorems/3fa39385-21c6-4d1c-9c1b-31d62617f44c
-- title:
--   PBFg: ev finset sum
-- statement:
--   The PBFg construction uses the ev finset sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenFrameFunctionCompare.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenFrameFunctionCompare.lean#L21-L26

import Mathlib
import Definitions.hex_49.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossTZeroRight
import Definitions.hex_76.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAwChainsBijective
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Definitions.hex_a4.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNaturalHomotopyEquivChainsConstantPresheaf
import Definitions.hex_c0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupChernKummerPullbackNaturality
import Definitions.hex_77.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvPullbackPgl
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_29.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackPushforwardFunctorial
import Definitions.hex_2b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelwiseEquivalenceIsEquivalence
import Definitions.hex_aa.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullColIsoPbfMap
import Definitions.hex_0f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupProductCastMkOfIsAlexanderWhitneyStatement
import Definitions.hex_6f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlexanderWhitneyCupDegreeZeroSupportCochainStatement
import Definitions.hex_b5.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleCochainApplyBisimplexStatement
import Definitions.hex_90.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFrameFunctionCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec GlobalTheory.EZ GlobalTheory.PBFc
open GlobalTheory GlobalTheory.PBFg

theorem GlobalTheory.PBFg.ev_finset_sum {R : Type} [CommRing R] {S : Spc} {I : Cx R} {n : ℤ} {ι : Type} [DecidableEq ι] (s : Finset ι)
    (c : ι → Cochain ((chains R).obj S) I n) (p : ℕ) (t : ℤ) (h : -(p : ℤ) + n = t) (U : Scheme.{0}) (x : Sx S p U) :
    ev (∑ j ∈ s, c j) p t h U x = ∑ j ∈ s, ev (c j) p t h U x := by sorry
