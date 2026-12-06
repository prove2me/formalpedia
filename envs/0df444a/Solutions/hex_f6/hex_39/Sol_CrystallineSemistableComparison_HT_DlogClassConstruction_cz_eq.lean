-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.DlogClassConstruction.cz_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:44:49.184768+00:00
-- url     : https://prove2.me/submissions/47dc5699-6ceb-4de1-abfa-becc2e34e503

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
import Theorems.hex_fb.hex_62.Thm_CrystallineSemistableComparison_HT_DlogClassConstruction_eps_rel
import Theorems.hex_36.hex_1f.Thm_CrystallineSemistableComparison_Auxfc_map_self
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_9b.hex_35.Thm_GlobalTheory_CompanionTheory_AlmostFinite_BS_ext
import Theorems.hex_7d.hex_d8.Thm_GlobalTheory_CompanionTheory_ConeLiftEx_exists_unit_lift
import Theorems.hex_73.hex_15.Thm_GlobalTheory_CompanionTheory_ConeLocal_CoefMemCmp_map_self
import Theorems.hex_51.hex_cc.Thm_GlobalTheory_CompanionTheory_ConeZcls_composable_arrows_map_zero_two
import Theorems.hex_f7.hex_de.Thm_GlobalTheory_CompanionTheory_ConeZcls_eps_sub
import Theorems.hex_34.hex_49.Thm_GlobalTheory_CompanionTheory_ConeZcls_exists_unit_lift
import Theorems.hex_34.hex_29.Thm_GlobalTheory_CompanionTheory_ConeZcls_map_self
import Theorems.hex_4a.hex_ab.Thm_GlobalTheory_CompanionTheory_ConeZcls_ub_isUnit
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_88.hex_49.Thm_P2M_UpperTheory_Reformulated_B_Yra8_main__17d1e40a08c0
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
theorem _root_.solution (Λ Λ' : CLiftK g D) : cz Λ' = cz Λ := by
  have hl : ∀ c, ∃ v : (g.obj c).Bˣ, Ideal.Quotient.mk (g.obj c).J ((v : (g.obj c).Bˣ) : (g.obj c).B) =
      ub (Λ.p c) (Λ'.p c) ((Λ.hp c).trans (Λ'.hp c).symm) :=
    fun c => exists_unit_lift (g.obj c) _ (ub_isUnit _ _ _)
  choose v hv using hl
  let F := sq (Fg g ((1 : ℕ) : ℤ)) (Fg g (((1 : ℕ) : ℤ) + 1))
  let ε : ∀ {c c' : C}, (c ⟶ c') → F.obj c' := fun {c c'} φ =>
    sqMk (Fg g ((1 : ℕ) : ℤ)) (Fg g (((1 : ℕ) : ℤ) + 1)) (T := c') (((eps Λ Λ' v φ : (g.obj c').Bˣ) : (g.obj c').B) - 1 : (g.obj c').B)
      (mem1 (g.obj c').δ (eps_sub Λ Λ' v hv φ))
  let e : CH.Cn F 1 := fun τ => ε (τ.map' 0 1)
  refine ((CrystallineSemistableComparison.P.cls_surj (CH.cx F) 2).2.2.1 _ _ _ _).2 ⟨e, ?_⟩
  funext σ
  have h0 : (F.map (toLast 0 σ)).hom (e (face 0 σ)) = ε (σ.map' 1 2) := map_self F σ (Fin.last 2) _ _
  have h1 : (F.map (toLast 1 σ)).hom (e (face 1 σ)) = ε (σ.map' 0 2) := map_self F σ (Fin.last 2) _ _
  have h2 : (F.map (toLast 2 σ)).hom (e (face 2 σ)) = (F.map (σ.map' 1 2)).hom (ε (σ.map' 0 1)) := rfl
  have p := eps_rel Λ Λ' v hv (σ.map' 0 1) (σ.map' 1 2) (σ.map' 0 2) (composable_arrows_map_zero_two σ)
  change ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • (F.map (toLast i σ)).hom (e (face i σ)) = fz Λ' σ - fz Λ σ
  rw [Fin.sum_univ_three, h0, h1, h2]
  have fin : ∀ {M : Type} [AddCommGroup M] (a b c d : M), a - b + c - d = 0 →
      (-1 : ℤ) ^ ((0 : Fin 3) : ℕ) • a + (-1 : ℤ) ^ ((1 : Fin 3) : ℕ) • b + (-1 : ℤ) ^ ((2 : Fin 3) : ℕ) • c = d := by
    intro M _ a b c d h
    change (-1 : ℤ) ^ 0 • a + (-1 : ℤ) ^ 1 • b + (-1 : ℤ) ^ 2 • c = d
    rw [← sub_eq_zero, ← h]
    norm_num
    abel
  exact fin _ _ _ _ (Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.2 p))
end CrystallineSemistableComparison.HT.DlogClassConstruction
