-- Prove2me | Theorems.hex_22.hex_09.Thm_GlobalTheory_RealMult_exists_rule_allObj_of_extend
-- name    : GlobalTheory.RealMult.exists_rule_allObj_of_extend
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:17:08.200914+00:00
-- url     : https://prove2.me/theorems/2209c529-07c5-57b2-b134-72c8bd06984a
-- title:
--   Real Mult: exists rule all Obj of extend
-- statement:
--   The Real Mult construction uses the exists rule all Obj of extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRuleAllObjOfExtend.lean#L17-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRuleAllObjOfExtend.lean#L17-L59

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_40.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitObj
import Definitions.hex_48.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRuleAllObjOfThreeTwo
import Definitions.hex_d3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfEqOnRapoportUnitSix
import Definitions.hex_35.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevObjRuleEqOfExtend
import Definitions.hex_65.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRuleUnitObj
import Definitions.hex_ff.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRuleAllObjOfExtend
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2f.hex_ba.Thm_GlobalTheory_AmpleLocal_Sc_extend
import Theorems.hex_23.hex_1d.Thm_GlobalTheory_CatCoh_Desc_IsSec_extend
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_44.hex_4c.Thm_GlobalTheory_SS_StalkDer_extend
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_3b.hex_3b.Thm_ReciprocityTheory_L2DbarEstimates_F_extend

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RealMult

theorem GlobalTheory.RealMult.exists_rule_allObj_of_extend : GlobalTheory.Published.DelignePappasModel → ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (𝔠 : FracId F) (R₀ R₁ : Type) [CommRing R₀]
  [CommRing R₁] [Algebra R₀ R₁], Function.Injective (algebraMap R₀ R₁) → ∀ (k : ℕ) (r₀ : Rule (rapObj 𝔠) R₀ k)
  (r₁ : Rule (trivialObjectCondition 𝔠) R₁ k),
  (∀ (R : Type) [CommRing R] [Algebra R₁ R] (X : Obj F 𝔠 (Sp R)) (hX : X.IsRapoport) (δ : X.DetGen),
    r₁.val R X trivial δ = (r₀.extend R₁).val R X hX δ) →
  ∃ r : Rule (trivialObjectCondition 𝔠) R₀ k, ∀ (R : Type) [CommRing R] [Algebra R₀ R] (X : Obj F 𝔠 (Sp R)) (hX : X.IsRapoport)
    (δ : X.DetGen), r.val R X trivial δ = r₀.val R X hX δ := by sorry
