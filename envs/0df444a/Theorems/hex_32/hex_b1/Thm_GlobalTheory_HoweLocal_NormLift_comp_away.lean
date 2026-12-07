-- Prove2me | Theorems.hex_32.hex_b1.Thm_GlobalTheory_HoweLocal_NormLift_comp_away
-- name    : GlobalTheory.HoweLocal.NormLift.comp_away
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:38:57.347868+00:00
-- url     : https://prove2.me/theorems/32b1a8ef-3ac0-594d-bfdc-9d961faf8871
-- title:
--   Norm Lift: comp away
-- statement:
--   The Norm Lift construction uses the comp away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapLiftEEqZero.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapLiftEEqZero.lean#L35-L39

import Mathlib
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureUAt
import Definitions.hex_d5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftECompFinOfAt
import Definitions.hex_a7.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapLiftEEqZero
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HoweLocal
open scoped TensorProduct Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.HoweLocal GlobalTheory.HoweLocal.NormLift
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.HoweLocal.NormLift.comp_away {B : Type} [CommRing B] [Algebra F B] (f : AF F →ₐ[F] B) (v : Pl F)
    (hf : ∀ b, f (GlobalTheory.LatVac.liftV v b) = 0) (y : Fv F v ⊗[F] E) (a : Fv F v) :
    f (Algebra.norm (AF F) (1 + GlobalTheory.HoweLocal.liftE v y : AF F ⊗[F] E)) = f (1 + GlobalTheory.LatVac.liftV v a) := by sorry
