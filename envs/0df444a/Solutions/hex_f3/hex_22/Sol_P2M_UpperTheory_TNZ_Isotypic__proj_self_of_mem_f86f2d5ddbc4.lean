-- Prove2me | solution 1 for P2M_UpperTheory_TNZ_Isotypic__proj_self_of_mem_f86f2d5ddbc4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T12:28:07.275077+00:00
-- url     : https://prove2.me/submissions/008bd24a-8138-463f-90aa-53f04762833c

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_80.hex_10.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Isotypic__571165af50da387d
import Theorems.hex_90.hex_5b.Thm_P2M_UpperTheory_TNZ_Isotypic__card_ne_zero__fde57f1c4dfe
import Theorems.hex_39.hex_8c.Thm_P2M_UpperTheory_TNZ_Isotypic__orth_self_d29aca60a448
import Theorems.hex_75.hex_8a.Thm_P2M_UpperTheory_TNZ_Isotypic__proj_apply_of_mem_4cb2f7845e8e
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_e9.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_proj
import Theorems.hex_b7.hex_40.Thm_P2M_PI_SerBridgeGLW_card_ne_zero__dc2cceebfad7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Module
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Isotypic₂
variable {Γ : Type*} [Group Γ] {V : Type*} [AddCommGroup V] [Module ℂ V]
variable [Fintype Γ]
namespace UpperTheory.TNZ.Isotypic₂
theorem _root_.solution (R : Γ →* Module.End ℂ V) (χ : Γ →* ℂˣ) {v : V} (hv : v ∈ eigSub R χ) :
    proj R χ v = v := by
  rw [proj_apply_of_mem R χ χ hv, orth_self, inv_mul_cancel₀ card_ne_zero', one_smul]
end UpperTheory.TNZ.Isotypic₂
