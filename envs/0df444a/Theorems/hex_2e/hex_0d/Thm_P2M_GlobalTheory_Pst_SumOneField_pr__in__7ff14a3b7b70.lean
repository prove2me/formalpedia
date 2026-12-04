-- Prove2me | Theorems.hex_2e.hex_0d.Thm_P2M_GlobalTheory_Pst_SumOneField_pr__in__7ff14a3b7b70
-- name    : P2M_GlobalTheory_Pst_SumOneField_pr__in__7ff14a3b7b70
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:43:47.282099+00:00
-- url     : https://prove2.me/theorems/2e0d9bee-3729-5e80-8adb-a8ac408373a9
-- title:
--   P2 M Global Theory Pst Sum One Field pr  in  7ff14a3b7b70: P2 M Global Theory Pst Sum One Field pr  in  7ff14a3b7b70
-- statement:
--   The P2 M Global Theory Pst Sum One Field pr  in  7ff14a3b7b70 construction uses the P2 M Global Theory Pst Sum One Field pr  in  7ff14a3b7b70 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PotSemistableParameterBlockSumEqDirectSum.lean#L101-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PotSemistableParameterBlockSumEqDirectSum.lean#L101-L101

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
import Definitions.hex_d0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlarge
import Definitions.hex_b3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteIsNilpotentOfUnipotent
import Definitions.hex_42.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumRepDeRhamIffAndMultiplicityAdd
import Definitions.hex_9b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PotSemistableParameterBlockSumEqDirectSum
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
open Formalism.BasicNotions.Loc GlobalTheory.Pst GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.SumOneField
open Module TensorProduct GlobalTheory.Pst.DpstMap
variable (k : Type) [Field k] (a b : ℕ)

theorem P2M_GlobalTheory_Pst_SumOneField_pr__in__7ff14a3b7b70 : pr₁ k a b ∘ₗ in₁ k a b = LinearMap.id := by sorry

alias «GlobalTheory».«Pst».«SumOneField».«pr₁_in₁» := P2M_GlobalTheory_Pst_SumOneField_pr__in__7ff14a3b7b70
