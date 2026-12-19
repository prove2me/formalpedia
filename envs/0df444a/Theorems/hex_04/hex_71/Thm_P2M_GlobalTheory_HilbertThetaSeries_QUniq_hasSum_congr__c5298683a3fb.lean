-- Prove2me | Theorems.hex_04.hex_71.Thm_P2M_GlobalTheory_HilbertThetaSeries_QUniq_hasSum_congr__c5298683a3fb
-- name    : P2M_GlobalTheory_HilbertThetaSeries_QUniq_hasSum_congr__c5298683a3fb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T15:05:25.484463+00:00
-- url     : https://prove2.me/theorems/0471d565-10e2-56c1-ac2b-4ffd40a09691
-- title:
--   P2 M Global Theory Hilbert Theta Series QUniq has Sum congr  c5298683a3fb: P2 M Global Theory Hilbert Theta Series QUniq has Sum congr  c5298683a3fb
-- statement:
--   The P2 M Global Theory Hilbert Theta Series QUniq has Sum congr  c5298683a3fb construction uses the P2 M Global Theory Hilbert Theta Series QUniq has Sum congr  c5298683a3fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ConstEqZero.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ConstEqZero.lean#L42-L43

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ConstEqZero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.QUniq

theorem P2M_GlobalTheory_HilbertThetaSeries_QUniq_hasSum_congr__c5298683a3fb {ι : Type} {f g : ι → ℂ} {d : ℂ} (h : HasSum f d) (e : ∀ i, g i = f i) : HasSum g d := by sorry

alias «GlobalTheory».«HilbertThetaSeries».«QUniq».«hasSum_congr'» := P2M_GlobalTheory_HilbertThetaSeries_QUniq_hasSum_congr__c5298683a3fb
