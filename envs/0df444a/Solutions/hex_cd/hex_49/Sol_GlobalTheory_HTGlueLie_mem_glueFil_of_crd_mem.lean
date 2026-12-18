-- Prove2me | solution 1 for GlobalTheory.HTGlueLie.mem_glueFil_of_crd_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T02:25:07.858542+00:00
-- url     : https://prove2.me/submissions/1fd2656f-99f4-4cbc-b301-8b951a14b331

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_5e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArtinianRingTsze
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_16.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystalGluedHodgeGraphFiltrationOrderStable
import Definitions.hex_d7.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieConditionModHodgeFiltrationStatement
import Definitions.hex_a4.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystalGluedHodgeGraphFiltrationLieCondition
import Theorems.hex_d4.hex_91.Thm_GlobalTheory_HTGlueLie_mem_glueFil_of_crd
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_60.hex_0c.Thm_GlobalTheory_LogDR_Chart_HasImage_sub_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.HTGlueLie
variable {k : Type} [Field k] {d : ℕ} (A₀ : Over (Sp k)) [GrpObj A₀]
namespace GlobalTheory.HTGlueLie
theorem _root_.solution (f : Fin d → (HdR A₀ →ₗ[k] HdR A₀)) (Z : Submodule k (HdR A₀)) (hZ : Z ≤ Fil A₀)
    (hf : ∀ j, ∀ x ∈ Z, f j x ∈ Fil A₀) (u : CrysC k d A₀)
    (hu : ∀ π : TrivSqZeroExt k (Fin d → k) →ₗ[k] k, crd A₀ π u ∈ Z) :
    u ∈ GlobalTheory.HTGlue.glueFil A₀ f :=
  mem_glueFil_of_crd A₀ f u (hZ (hu _)) fun j => sub_mem (hZ (hu _)) (hf j _ (hu _))
end GlobalTheory.HTGlueLie
