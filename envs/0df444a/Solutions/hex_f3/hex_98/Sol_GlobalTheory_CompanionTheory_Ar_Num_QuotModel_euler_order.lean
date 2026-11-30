-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.QuotModel.euler_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:54:28.767993+00:00
-- url     : https://prove2.me/submissions/631c7a7f-ea2d-4c59-8ac6-24318d63baf2

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_38.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero
import Theorems.hex_fe.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_trivFlagMod_euler
import Theorems.hex_a2.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_not_trivFlagMod_one
import Theorems.hex_d4.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_transc_genT
import Theorems.hex_59.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_genT_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.QuotModel
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles GlobalTheory.CompanionTheory.Ar.Num
open Polynomial
namespace GlobalTheory.CompanionTheory.Ar.Num.QuotModel
theorem _root_.solution :
    TrivFlagMod ℤ 2 (pt genT) 2 ![fun _ => -1, fun _ => 1] ∧
    ¬ TrivFlagMod ℤ 2 (pt genT) 2 ![fun _ => 1, fun _ => -1] :=
  ⟨trivFlagMod_euler _ genT_ne_zero, not_trivFlagMod_one (by decide) genT_ne_zero
    (transcendental_iff_injective.1 transc_genT)
    (transcendental_iff_injective.1 fun h => transc_genT (by simpa using h.inv)) _ rfl⟩
end GlobalTheory.CompanionTheory.Ar.Num.QuotModel
