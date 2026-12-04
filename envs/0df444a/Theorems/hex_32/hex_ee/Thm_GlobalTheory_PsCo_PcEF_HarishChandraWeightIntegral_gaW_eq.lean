-- Prove2me | Theorems.hex_32.hex_ee.Thm_GlobalTheory_PsCo_PcEF_HarishChandraWeightIntegral_gaW_eq
-- name    : GlobalTheory.PsCo.PcEF.HarishChandraWeightIntegral.gaW_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:42:24.262466+00:00
-- url     : https://prove2.me/theorems/32ee7ab8-7695-5018-8e4a-187481bbd379
-- title:
--   Harish Chandra Weight Integral: ga W eq
-- statement:
--   The Harish Chandra Weight Integral construction uses the ga W eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraWeightIntegralDominant.lean#L48-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraWeightIntegralDominant.lean#L48-L67

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_f5.hex_45.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ExistsNonzeroPhysicalHighestWeightVectorTensFock
import Definitions.hex_31.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraWeightIntegralDominant
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.PcEG
noncomputable section
open Finset ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.HarishChandraWeightIntegral
variable {n : ℕ}

theorem GlobalTheory.PsCo.PcEF.HarishChandraWeightIntegral.gaW_eq (ε : Fin n → Bool) (lam : Fin n → ℝ) (m : Fin n → ℤ)
    (hm : ∀ a, lam a + ((n : ℝ) - 1) / 2 = m a) (a : Fin n) :
    gaW ε lam a = ((m a - (if ε a then 0 else (pOf ε : ℤ)) - ReciprocityTheory.ChartRestriction.TR.Weyl.rhoK ε a : ℤ) : ℝ) := by sorry
