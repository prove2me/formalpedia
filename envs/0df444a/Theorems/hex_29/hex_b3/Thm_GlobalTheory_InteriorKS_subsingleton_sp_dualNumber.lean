-- Prove2me | Theorems.hex_29.hex_b3.Thm_GlobalTheory_InteriorKS_subsingleton_sp_dualNumber
-- name    : GlobalTheory.InteriorKS.subsingleton_sp_dualNumber
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:15:30.987102+00:00
-- url     : https://prove2.me/theorems/29b36359-0f1a-57ae-a481-7e28fb733bed
-- title:
--   Interior KS: subsingleton sp dual Number
-- statement:
--   The Interior KS construction uses the subsingleton sp dual Number property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsingletonSpDualNumber.lean#L25-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsingletonSpDualNumber.lean#L25-L37

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerZeroTangentTrivial
import Definitions.hex_c3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupLiftTangentPhiLinear
import Definitions.hex_d3.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupLiftTangentPhiAdditive
import Definitions.hex_d8.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionDualNumberPointEqConstantCharZero
import Definitions.hex_93.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoTangentPullConstantDeformation
import Definitions.hex_49.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EndoConstantFamilyDualNumbersEqBaseChange
import Definitions.hex_9b.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsConstKOfLocDerK
import Definitions.hex_ab.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGlobalLocDerOfIsCob
import Definitions.hex_58.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ConstThickeningFieldStructure
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_47.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonSpDualNumber
import Theorems.hex_03.hex_7a.Thm_GlobalTheory_DualRigidity_subsingleton_sp_dualNumber
import Theorems.hex_4f.hex_8f.Thm_GlobalTheory_EpsAct_subsingleton_sp_dualNumber

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory MonObj MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.InteriorKS

theorem GlobalTheory.InteriorKS.subsingleton_sp_dualNumber (K : Type) [Field K] : Subsingleton (Sp (DualNumber K)) := by sorry
