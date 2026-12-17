-- Prove2me | Theorems.hex_41.hex_d8.Thm_GlobalTheory_RealMult_ModelValGlue_eq_of_loc
-- name    : GlobalTheory.RealMult.ModelValGlue.eq_of_loc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:14:15.328861+00:00
-- url     : https://prove2.me/theorems/41d88e3f-2ccc-5959-a1eb-b78b1c0d4dba
-- title:
--   Model Val Glue: eq of loc
-- statement:
--   The Model Val Glue construction uses the eq of loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueIsModelVal.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueIsModelVal.lean#L62-L64

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_40.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitObj
import Definitions.hex_9d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDPModel
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_49.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRuleUnitObjOfCovers
import Definitions.hex_f9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineNbhdDetGen
import Definitions.hex_f0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsModelVal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_80.hex_a8.Thm_GlobalTheory_Reg_TieUniq_eq_of_loc
import Theorems.hex_96.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_Chart_eq_of_loc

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
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.ModelValGlue
open GlobalTheory.RealMult.RuleDescend (detCorr_comp isPullBy_comp)

theorem GlobalTheory.RealMult.ModelValGlue.eq_of_loc {R : Type} [CommRing R] {s : Set R} (hs : Ideal.span s = ⊤) {x y : R}
    (h : ∀ g : s, algebraMap R (Localization.Away (g : R)) x = algebraMap R _ y) : x = y := by sorry
