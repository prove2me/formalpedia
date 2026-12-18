-- Prove2me | Theorems.hex_08.hex_d5.Thm_GlobalTheory_RealMult_Rule_eq_of_eq_on_rapoport_unit_six
-- name    : GlobalTheory.RealMult.Rule.eq_of_eq_on_rapoport_unit_six
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:51:39.791325+00:00
-- url     : https://prove2.me/theorems/08d563d3-0c74-5698-a9a0-fe3c69c657d6
-- title:
--   Rule: eq of eq on rapoport unit six
-- statement:
--   The Rule construction uses the eq of eq on rapoport unit six property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfEqOnRapoportUnitSix.lean#L70-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfEqOnRapoportUnitSix.lean#L70-L111

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_40.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitObj
import Definitions.hex_c5.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AgreeOn
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_34.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModularRuleExtOfLevelTwelveStatement
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalAffineDeterminantGeneratorStatement
import Definitions.hex_76.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenLocalFactorizationStatement
import Definitions.hex_5c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantGeneratorRuleBaseChangeStatement
import Definitions.hex_38.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatNormalFibersOpenExtensionStatement
import Definitions.hex_d3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfEqOnRapoportUnitSix
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RealMult

theorem GlobalTheory.RealMult.Rule.eq_of_eq_on_rapoport_unit_six : GlobalTheory.Published.DelignePappasModel → ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (𝔠 : FracId F)
  (R₀ : Type) [CommRing R₀] (k : ℕ) (s t : Rule (unitObj 𝔠 6) R₀ k),
  (∀ (R : Type) [CommRing R] [Algebra R₀ R] (X : Obj F 𝔠 (Sp R)) (h : IsUnit ((6 : ℕ) : R)), X.IsRapoport →
    ∀ δ : X.DetGen, s.val R X h δ = t.val R X h δ) → s = t := by sorry
