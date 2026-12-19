-- Prove2me | Theorems.hex_36.hex_b4.Thm_GlobalTheory_LamChi_norm_aut
-- name    : GlobalTheory.LamChi.norm_aut
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T18:55:36.602157+00:00
-- url     : https://prove2.me/theorems/36b4db79-82ee-50a6-a920-9d2539d1ea32
-- title:
--   Lam Chi: norm aut
-- statement:
--   The Lam Chi construction uses the norm aut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ApplyPolyOfStable.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ApplyPolyOfStable.lean#L25-L26

import Mathlib
import Definitions.hex_90.hex_72.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamFROfIsLamF
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_1a.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThNSpec
import Definitions.hex_33.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OpLDOneSubMemTriv
import Definitions.hex_db.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRestrict
import Definitions.hex_f4.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommGaloisActionModularTower
import Definitions.hex_bd.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerBAdmissibleHeckeCommute
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFunctionalValueModPrimePowUniqueOddWeight
import Definitions.hex_ed.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeDiamondActionStatement
import Definitions.hex_19.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsInertiaFixedNearAlmostFixedCoefficientsStatement
import Definitions.hex_6f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyPolyOfStable
import Theorems.hex_aa.hex_17.Thm_P2M_Formalism_BasicNotions_Examples__LB_norm_aut_906809479f72

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.CyclotomicQExpansion GlobalTheory.KummerEisensteinGalois
open scoped TensorProduct MatrixGroups Matrix
open GlobalTheory.LambdaValuationPowers
open GlobalTheory GlobalTheory.LamChi
open GlobalTheory.LamPr
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.LamChi.norm_aut (τ : Qbar l ≃ₐ[ℚ_[l]] Qbar l) (x : Qbar l) : ‖τ x‖ = ‖x‖ := by sorry
