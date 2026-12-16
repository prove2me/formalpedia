-- Prove2me | Theorems.hex_0f.hex_df.Thm_GlobalTheory_RealMult_eq_zero_of_forall_away
-- name    : GlobalTheory.RealMult.eq_zero_of_forall_away
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:54:18.463123+00:00
-- url     : https://prove2.me/theorems/0fdf8e7c-5d38-56a2-b7d5-d20ab5404a2c
-- title:
--   Real Mult: eq zero of forall away
-- statement:
--   The Real Mult construction uses the eq zero of forall away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfEqOnRapoportUnitSix.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfEqOnRapoportUnitSix.lean#L20-L31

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
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.RealMult.eq_zero_of_forall_away {R : Type} [CommRing R] (d : R)
    (h : ∀ p : PrimeSpectrum R, ∃ f : R, f ∉ p.asIdeal ∧ algebraMap R (Localization.Away f) d = 0) : d = 0 := by sorry
