-- Prove2me | Theorems.hex_2f.hex_d3.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_conv_mem_mtSub
-- name    : CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.conv_mem_mtSub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:22:27.160379+00:00
-- url     : https://prove2.me/theorems/2fd3397e-23c6-5e20-859c-8b946b3d8442
-- title:
--   Mch: conv mem mt Sub
-- statement:
--   The Mch construction uses the conv mem mt Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/MatchB.lean#L109-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/MatchB.lean#L109-L131

import Definitions.hex_f7.hex_b6.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchA
import Definitions.hex_1a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_GaussBinomialTwistedSumIdentityStatement
import Definitions.hex_c2.hex_33.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LGrp GlobalTheory.WeylGL
open GlobalTheory.LFun.SatCompare GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.SplitHecke (IntM GInt Hk Reps tr yw nKer)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
local notation "𝒪" => HeightOneSpectrum.adicCompletionIntegers K v

theorem CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.conv_mem_mtSub {c t : ℕ} : ∀ f' ∈ mtSub v c t, ∀ g' ∈ mtSub v c t,
    conv (KGL v (c + t)) f' g' ∈ mtSub v c t := by sorry
