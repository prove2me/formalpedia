-- Prove2me | Theorems.hex_26.hex_d5.Thm_GlobalTheory_RealMult_RuleDescend_descend_val_eq
-- name    : GlobalTheory.RealMult.RuleDescend.descend_val_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:15:30.085491+00:00
-- url     : https://prove2.me/theorems/26d5f82b-b81e-5e51-8b65-23a60e54428a
-- title:
--   Rule Descend: descend val eq
-- statement:
--   The Rule Descend construction uses the descend val eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRuleUnitObjOfCovers.lean#L184-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRuleUnitObjOfCovers.lean#L184-L187

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_40.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitObj
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_49.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRuleUnitObjOfCovers
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_d3.hex_00.Thm_GlobalTheory_EquivDesc_descend
import Theorems.hex_4d.hex_09.Thm_GlobalTheory_Ex_TorsDesc_descend
import Theorems.hex_84.hex_df.Thm_GlobalTheory_KeyKa_KoszulEx_Ex_descend
import Theorems.hex_5b.hex_bd.Thm_GlobalTheory_KosResidueExact_descend
import Theorems.hex_08.hex_52.Thm_GlobalTheory_PureType_IsHomFamily_descend
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_9e.hex_aa.Thm_GlobalTheory_ZH_TwSec_Cob_descend
import Theorems.hex_68.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_descend
import Theorems.hex_37.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_descend

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.RuleDescend
variable {F : Type} [Field F] [NumberField F] {𝔠 : FracId F}
  {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
variable {N : ℕ} {R₀ : Type} [CommRing R₀] {k : ℕ}

theorem GlobalTheory.RealMult.RuleDescend.descend_val_eq (hN : HasLevelCovers 𝔠 N) (r : Rule (levObj 𝔠 N) R₀ k) [Algebra R₀ R]
    (X : Obj F 𝔠 (Sp R)) (h : IsUnit (N : R)) (δ : X.DetGen) {x : R} (hx : IsVal r X δ x) :
    (descend hN r).val R X h δ = x := by sorry
