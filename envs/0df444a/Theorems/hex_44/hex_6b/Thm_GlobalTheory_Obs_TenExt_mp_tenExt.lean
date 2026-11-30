-- Prove2me | Theorems.hex_44.hex_6b.Thm_GlobalTheory_Obs_TenExt_mp_tenExt
-- name    : GlobalTheory.Obs.TenExt.mp_tenExt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:55:58.256114+00:00
-- url     : https://prove2.me/theorems/446b1472-6bd4-5ad8-8288-d571cfe378f0
-- title:
--   Ten Ext: mp ten Ext
-- statement:
--   The Ten Ext construction uses the mp ten Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitMpTenExtIff.lean#L60-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitMpTenExtIff.lean#L60-L61

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_95.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingH1InvertingMorphisms
import Definitions.hex_b8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitMpTenExtIff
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
open CategoryTheory GlobalTheory.CatCoh
open scoped TensorProduct
open GlobalTheory GlobalTheory.Obs GlobalTheory.Obs.TenExt
variable {R : Type} [CommRing R] (N : Type) [AddCommGroup N] [Module R N]
variable {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)

theorem GlobalTheory.Obs.TenExt.mp_tenExt {T T' : C} (φ : T ⟶ T') (c : (tenExt N F).obj T) :
    mp (tenExt N F) φ c = tenMap N F φ c := by sorry
