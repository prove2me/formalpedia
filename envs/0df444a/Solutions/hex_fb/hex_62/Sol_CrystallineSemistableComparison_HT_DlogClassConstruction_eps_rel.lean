-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.DlogClassConstruction.eps_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:42:44.239663+00:00
-- url     : https://prove2.me/submissions/b716705d-1fea-4652-800c-fceac9fd37f5

import Mathlib
import Definitions.hex_f1.hex_9c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ClsZeroOfRep
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Definitions.hex_4f.hex_ee.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_PowKPull
import Definitions.hex_89.hex_c2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsFirstChernDeRhamUnique
import Definitions.hex_7b.hex_57.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_KIsoPf
import Definitions.hex_77.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeFiltrationViaTruncation
import Definitions.hex_b8.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClosed
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
import Definitions.hex_e9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConeLift
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_a2.hex_0b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_DlogClassExistsUnique
import Theorems.hex_a5.hex_0e.Thm_CrystallineSemistableComparison_HT_DlogClassConstruction_five
import Theorems.hex_6a.hex_ca.Thm_CrystallineSemistableComparison_P_five
import Theorems.hex_3b.hex_a8.Thm_GlobalTheory_CompanionTheory_ConeTopChart_key
import Theorems.hex_64.hex_3e.Thm_GlobalTheory_CompanionTheory_ConeUnit_r_sub_mem
import Theorems.hex_f7.hex_de.Thm_GlobalTheory_CompanionTheory_ConeZcls_eps_sub
import Theorems.hex_0f.hex_5e.Thm_GlobalTheory_CompanionTheory_ConeZcls_rr_eq
import Theorems.hex_54.hex_84.Thm_GlobalTheory_CompanionTheory_GeoAlgInd_val_mul
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_88.hex_49.Thm_P2M_UpperTheory_Reformulated_B_Yra8_main__17d1e40a08c0
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb
open GlobalTheory.CatH (face toLast)
open CrystallineSemistableComparison.HT.DlogClassConstruction
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
  {C : Type 1} [Category.{0} C] {g : C ⥤ Thick (smFun X q)} {D : E.LineData X}
open GlobalTheory.CompanionTheory.ConeZcls
namespace CrystallineSemistableComparison.HT.DlogClassConstruction
theorem _root_.solution (Λ Λ' : CLiftK g D) (v : ∀ c, (g.obj c).Bˣ)
    (hv : ∀ c, Ideal.Quotient.mk (g.obj c).J ((v c : (g.obj c).Bˣ) : (g.obj c).B) =
      ub (Λ.p c) (Λ'.p c) ((Λ.hp c).trans (Λ'.hp c).symm)) {c₀ c₁ c₂ : C} (φ : c₀ ⟶ c₁) (ψ : c₁ ⟶ c₂) (χ : c₀ ⟶ c₂)
    (hχ : χ = φ ≫ ψ) : ((Units.val (eps Λ Λ' v ψ) - 1) - (Units.val (eps Λ Λ' v χ) - 1) + (g.map ψ).φ (Units.val (eps Λ Λ' v φ) - 1)) -
      ((Units.val (rr Λ' φ ψ χ) - 1) - (Units.val (rr Λ φ ψ χ) - 1)) ∈ pdP (g.obj c₂).δ 2 := by
  have e0 := (g.map ψ).hle (eps_sub Λ Λ' v hv φ)
  rw [Ideal.mem_comap, map_sub, map_one] at e0
  have key := rr_eq Λ Λ' v φ ψ χ hχ
  have key' := congrArg Units.val (mul_inv_eq_iff_eq_mul.1 key.symm).symm
  rw [Units.val_mul, Units.val_mul, Units.val_mul] at key'
  rw [map_sub, map_one]
  exact five (g.obj c₂).δ (GlobalTheory.CompanionTheory.ConeUnit.r_sub_mem Λ' φ ψ χ hχ) (GlobalTheory.CompanionTheory.ConeUnit.r_sub_mem Λ φ ψ χ hχ) e0
    (eps_sub Λ Λ' v hv ψ) (eps_sub Λ Λ' v hv χ) key'
end CrystallineSemistableComparison.HT.DlogClassConstruction
