-- Prove2me | Theorems.hex_07.hex_27.Thm_GlobalTheory_Mem_Chr_CharModel_principal_unr
-- name    : GlobalTheory.Mem.Chr.CharModel.principal_unr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:54:15.228902+00:00
-- url     : https://prove2.me/theorems/0727e9c8-3405-53a2-8095-ba1cf8959413
-- title:
--   Char Model: principal unr
-- statement:
--   The Char Model construction uses the principal unr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/AbsCharNotUnitary.lean#L364-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/AbsCharNotUnitary.lean#L364-L368

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_87.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ValuedAlgebraMapEqOne
import Definitions.hex_31.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_DiagUnitsEqLocalIdele
import Definitions.hex_6f.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsUnitaryOfOrder
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.CharModel
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.Mem.Chr.CharModel.principal_unr (χ : HChar F) (h : ∀ v, χ.UnrAt v) (k : Fˣ) :
    ∏ᶠ v : HeightOneSpectrum (𝓞 F), χ.val v ^ ordF v k = (χ.inf k)⁻¹ := by sorry
