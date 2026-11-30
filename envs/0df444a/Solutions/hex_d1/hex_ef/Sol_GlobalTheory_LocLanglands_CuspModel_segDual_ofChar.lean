-- Prove2me | solution 1 for GlobalTheory.LocLanglands.CuspModel.segDual_ofChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:37:34.338934+00:00
-- url     : https://prove2.me/submissions/ba203150-008a-45a2-9345-843aa2f465db

import Mathlib
import Definitions.hex_ae.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CuspLaws
import Definitions.hex_f6.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_HasPairGammaZeroIff
import Definitions.hex_f0.hex_85.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSteinberg_c89f3f0c88ae6baa
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_01.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivContraOfChar
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexive
import Definitions.hex_f8.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CuspLawsOfLawsLit
import Theorems.hex_98.hex_10.Thm_GlobalTheory_LocLanglands_CuspModel_dualCl_ofChar
import Theorems.hex_8f.hex_05.Thm_GlobalTheory_LocGL_IrrGL_tw_ofChar
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_4d.hex_4f.Thm_GlobalTheory_SmGL_absPow_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.CuspModel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.LocLanglands.CuspModel
theorem _root_.solution (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) (hχ' : IsSmoothChar χ⁻¹) (l : ℕ) (hl : 0 < l) :
    SegDual (Segment.ofChar χ hχ l hl) ((Segment.ofChar χ⁻¹ hχ' l hl).nu (1 - (l : ℂ))) := by
  refine ⟨rfl, ?_⟩
  change DualCl ((IrrGL.ofChar χ hχ).nu ((l : ℂ) - 1)) ((IrrGL.ofChar χ⁻¹ hχ').nu (1 - (l : ℂ)))
  rw [IrrGL.nu, IrrGL.nu, IrrGL.tw_ofChar, IrrGL.tw_ofChar]
  refine dualCl_ofChar _ _ _ _ ?_
  rw [mul_inv, ← absPow_neg, neg_sub]
end GlobalTheory.LocLanglands.CuspModel
