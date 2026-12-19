-- Prove2me | Theorems.hex_00.hex_49.Thm_GlobalTheory_CoefCoord_norm_sub_val_le
-- name    : GlobalTheory.CoefCoord.norm_sub_val_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T15:03:06.209054+00:00
-- url     : https://prove2.me/theorems/00496160-3f3a-5c1e-8b2e-9afd3f165e03
-- title:
--   Coef Coord: norm sub val le
-- statement:
--   The Coef Coord construction uses the norm sub val le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormLeOneOfIsIntegral.lean#L83-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormLeOneOfIsIntegral.lean#L83-L96

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ZetaSysUOfHalves
import Definitions.hex_b0.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfIsIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries
open GlobalTheory GlobalTheory.CoefCoord
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CoefCoord.norm_sub_val_le (m : ℕ) (a : ℤ_[l]) :
    ‖algebraMap ℤ_[l] (PadicAlgCl l) a - (((PadicInt.toZModPow m a).val : ℕ) : PadicAlgCl l)‖
      ≤ ‖((l : ℕ) : PadicAlgCl l) ^ m‖ := by sorry
