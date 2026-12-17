-- Prove2me | Theorems.hex_0e.hex_6c.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__KStable_exp_mem_Kset_ccdf1c8ad464
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__KStable_exp_mem_Kset_ccdf1c8ad464
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:02:14.503202+00:00
-- url     : https://prove2.me/theorems/0e6cd5dc-0b87-5986-8ca7-f16c7f915f1e
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  KStable exp mem Kset ccdf1c8ad464: P2 M Global Theory Companion Theory Hypotheses  KStable exp mem Kset ccdf1c8ad464
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  KStable exp mem Kset ccdf1c8ad464 construction uses the P2 M Global Theory Companion Theory Hypotheses  KStable exp mem Kset ccdf1c8ad464 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SkewOfCommute.lean#L26-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SkewOfCommute.lean#L26-L43

import Mathlib
import Definitions.hex_59.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HolomorphicDiscreteSeries
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_c7.hex_42.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesLowestKTypeOfClassification
import Definitions.hex_93.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DRepCEqDsigC
import Definitions.hex_63.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SkewOfCommute
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_bd.hex_19.Thm_Formalism_L2_SG_Pf_admitted_SkewDerivative_exp_mem_Kset
import Theorems.hex_d8.hex_16.Thm_ReciprocityTheory_ChartRestriction_DS_exp_mem_Kset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.GKLie GlobalTheory.CompanionTheory.GKClosure GlobalTheory.CompanionTheory.Hypotheses₂
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.KStable
variable {n : ℕ} {ε : Fin n → Bool}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__KStable_exp_mem_Kset_ccdf1c8ad464 {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ lieSet ε) (hc : X * Jm ε = Jm ε * X) (t : ℝ) :
    NormedSpace.exp (t • X) ∈ Kset ε := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«KStable».«exp_mem_Kset» := P2M_GlobalTheory_CompanionTheory_Hypotheses__KStable_exp_mem_Kset_ccdf1c8ad464
