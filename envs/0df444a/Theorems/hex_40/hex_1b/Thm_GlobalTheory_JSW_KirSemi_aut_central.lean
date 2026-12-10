-- Prove2me | Theorems.hex_40.hex_1b.Thm_GlobalTheory_JSW_KirSemi_aut_central
-- name    : GlobalTheory.JSW.KirSemi.aut_central
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T21:05:12.680773+00:00
-- url     : https://prove2.me/theorems/401b9a9a-9924-5dec-a89b-be6a5066c5cb
-- title:
--   Kir Semi: aut central
-- statement:
--   The Kir Semi construction uses the aut central property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KirillovSemilocalSmoothBump.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KirillovSemilocalSmoothBump.lean#L52-L59

import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_98.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KirillovSemilocalMirabolicWhittakerStatement
import Definitions.hex_f9.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMirabolicScalarUnitaryDecompositionArchimeStatement
import Definitions.hex_d2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousGlobalWhittakerCoefficientArchimedeanStatement
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFieldUnitMemOpenArchimedeanUnitsStatement
import Definitions.hex_cd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KirillovSemilocalSmoothBump
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix
open scoped ContDiff
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.KirSemi
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.JSW.KirSemi.aut_central {φ : Sm E a} (hφ : IsAutForm φ) (α : Eˣ) (g : GA E a) :
    φ.1 (g * ratGL E a (Units.map (Matrix.scalar (Fin a) : E →+* Matrix (Fin a) (Fin a) E).toMonoidHom α)) = φ.1 g := by sorry
