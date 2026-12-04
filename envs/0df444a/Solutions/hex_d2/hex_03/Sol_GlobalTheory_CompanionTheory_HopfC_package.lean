-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.package
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:33:35.641972+00:00
-- url     : https://prove2.me/submissions/151e6cff-861b-4765-a987-ae68454408bd

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_0f.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleCoboundaryFormulaStatement
import Definitions.hex_02.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleCoboundaryDegreeZeroStatement
import Definitions.hex_44.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleCup1FormulaPositiveDegreeStatement
import Definitions.hex_fd.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleCup1DegreeZeroFormulaStatement
import Definitions.hex_64.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BisimplicialValueOfFactorPullbacksStatement
import Definitions.hex_09.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegenerateFaceOfOneCocycleEqZeroStatement
import Definitions.hex_ad.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionNaturalInFaceMapsStatement
import Definitions.hex_e6.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionMulLeftRightAndOneStatement
import Definitions.hex_e4.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLinearInFunctionalStatement
import Definitions.hex_63.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitUniversalEqPullbackBoxEvaluationStatement
import Definitions.hex_2e.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoxEvaluationPullbackLeftRightStatement
import Definitions.hex_ab.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLoweringDerivationFormulaStatement
import Definitions.hex_71.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowDegreeCocyclesLiftToNerveStatement
import Definitions.hex_3d.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowDegreeComparisonIndependentOfChoiceStatement
import Definitions.hex_8b.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupProductCompatibleWithComparisonStatement
import Definitions.hex_25.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SteinCocyclesDegreeZeroAreConstantsStatement
import Definitions.hex_cd.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteFunctorCategoryOfMeetLatticeStatement
import Definitions.hex_6a.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VectorSpaceHasBasisOfDimensionStatement
import Definitions.hex_60.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExteriorSquareTransportAlongEquivStatement
import Definitions.hex_af.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransferSumProjectionsDegreeZero
import Theorems.hex_56.hex_c6.Thm_GlobalTheory_CompanionTheory_HopfC_cup1_one
import Theorems.hex_73.hex_e0.Thm_GlobalTheory_CompanionTheory_HopfC_TT_p
import Theorems.hex_da.hex_60.Thm_GlobalTheory_CompanionTheory_HopfC_TT_q
import Theorems.hex_64.hex_7a.Thm_GlobalTheory_CompanionTheory_HopfC_transfer_sum_projections_degree_zero
import Theorems.hex_de.hex_70.Thm_GlobalTheory_CompanionTheory_HopfC_exists_ext
import Theorems.hex_51.hex_d8.Thm_GlobalTheory_CompanionTheory_HopfC_UU_key
import Theorems.hex_2f.hex_00.Thm_GlobalTheory_CompanionTheory_HopfC_exists_Tc
import Theorems.hex_4c.hex_40.Thm_GlobalTheory_CompanionTheory_HopfC_bij_pullH
import Theorems.hex_01.hex_bc.Thm_GlobalTheory_CatCoh_H1_mk_eq_mk
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_0a.hex_c2.Thm_GlobalTheory_CatCoh_H2_mk_eq_mk
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_df.hex_8e.Thm_GlobalTheory_CechDR_Hyp1_mk_eq_mk
import Theorems.hex_3a.hex_53.Thm_GlobalTheory_CechDR_Hyp1_mk_surjective
import Theorems.hex_03.hex_88.Thm_GlobalTheory_CechDR_Hyp2_mk_eq_mk
import Theorems.hex_80.hex_54.Thm_GlobalTheory_CechDR_Hyp2_mk_surjective
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_b8.hex_34.Thm_GlobalTheory_CechDR_cechDeRhamTotalCocyclesTwo_one
import Theorems.hex_0e.hex_74.Thm_GlobalTheory_CompanionTheory_HopfC_HH_mk_eq_mk
import Theorems.hex_e4.hex_1d.Thm_GlobalTheory_CompanionTheory_HopfC_HH_mk_surjective
import Theorems.hex_cf.hex_33.Thm_GlobalTheory_CompanionTheory_HopfC_Lc_mk
import Theorems.hex_85.hex_f6.Thm_GlobalTheory_CompanionTheory_HopfC_pullH_Lc
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_CompanionTheory_HopfC_pullH_mk
import Theorems.hex_60.hex_9d.Thm_GlobalTheory_T_box_evaluation_pullback_left_right
import Theorems.hex_b2.hex_f5.Thm_GlobalTheory_T_unitUniversal_eq_pullback_box_evaluation
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] {F : C ⥤ CommAlgCat.{0} R}
namespace GlobalTheory.CompanionTheory.HopfC
theorem _root_.solution (hR : IsField R) [∀ p, Finite (Fin (p + 1) ⥤ C)] (F : C ⥤ CommAlgCat.{0} R)
    (hdd : ∀ f : Cn F 0, dn F 1 (dn F 0 f) = 0) (hS : ∀ f : Cn F 0, dn F 0 f = 0 → ∃ r : R, f = r • (1 : Cn F 0))
    {D : Type} [Category.{0} D] (G : D ⥤ CommAlgCat.{0} R) (π : CoefMap (RingHom.id R) (box F) G)
    (m : CoefMap (RingHom.id R) F G) (hπ : AllQIso π)
    (hprim : ∀ x : HH F 1, pullH m 1 x = pullH π 1 (pullH (boxL F) 1 x + pullH (boxR F) 1 x))
    (T₀ : C) (ε : F.obj T₀ →ₐ[R] R)
    (hc : ∀ (y : HH F 2) (w : HH (box F) 2), pullH π 2 w = pullH m 2 y → pullH (boxE F T₀ ε) 2 w = y) :
    ∃ (one : HH F 0) (D' : ∀ n, Module.Dual R (HH F 1) → HH F (n + 1) →ₗ[R] HH F n) (τ : ∀ n, HH F n →ₗ[R] HH F n),
      one = HH.mk F 0 ⟨1, by rw [LinearMap.mem_ker, dn_eq, Fin.sum_univ_two]; simp⟩ ∧ (∀ x, Lc F 0 x one = x) ∧
      (∀ l x, D' 0 l x = l x • one) ∧
      (∀ n l x z, D' (n + 1) l (Lc F (n + 1) x z) = l x • τ (n + 1) z - Lc F n x (D' n l z)) ∧
      (∀ n x z, τ (n + 2) (Lc F (n + 1) x z) = Lc F (n + 1) x (τ (n + 1) z)) ∧ (∀ x, τ 1 x = x) ∧ ∀ y, τ 2 y = y := by
  have hbij := fun n => GlobalTheory.CompanionTheory.HopfC.bij_pullH hπ n
  obtain ⟨eπ, heπ⟩ : ∃ e : ∀ n, GlobalTheory.CompanionTheory.HopfC.HH (MainStatements.Hodge.box F) n ≃ₗ[R] GlobalTheory.CompanionTheory.HopfC.HH G n,
      ∀ n w, e n w = GlobalTheory.CompanionTheory.HopfC.pullH π n w :=
    ⟨fun n => LinearEquiv.ofBijective (GlobalTheory.CompanionTheory.HopfC.pullH π n) (hbij n), fun _ _ => rfl⟩
  have hsymm : ∀ n y w, (eπ n).symm y = w ↔ y = GlobalTheory.CompanionTheory.HopfC.pullH π n w := fun n y w => by
    rw [LinearEquiv.symm_apply_eq, heπ]
  have hmul : ∀ k (x : GlobalTheory.CompanionTheory.HopfC.HH F 1) (z : GlobalTheory.CompanionTheory.HopfC.HH F k),
      (eπ (k + 1)).symm (GlobalTheory.CompanionTheory.HopfC.pullH m (k + 1) (GlobalTheory.CompanionTheory.HopfC.Lc F k x z)) =
        GlobalTheory.CompanionTheory.HopfC.Lc (MainStatements.Hodge.box F) k ((eπ 1).symm (GlobalTheory.CompanionTheory.HopfC.pullH m 1 x)) ((eπ k).symm (GlobalTheory.CompanionTheory.HopfC.pullH m k z)) := by
    intro k x z
    rw [hsymm, GlobalTheory.CompanionTheory.HopfC.pullH_Lc, GlobalTheory.CompanionTheory.HopfC.pullH_Lc, ← heπ, ← heπ,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hext : ∀ l : Module.Dual R (GlobalTheory.CompanionTheory.HopfC.HH F 1), ∃ l' : MainStatements.Hodge.Cn F 1 →ₗ[R] R,
      l' ∘ₗ MainStatements.Hodge.dn F 0 = 0 ∧ ∀ x : GlobalTheory.CompanionTheory.HopfC.Zc F 1, l' x.1 = l (GlobalTheory.CompanionTheory.HopfC.HH.mk F 1 x) := by
    intro l
    obtain ⟨g, hg⟩ := GlobalTheory.CompanionTheory.HopfC.exists_ext hR (GlobalTheory.CompanionTheory.HopfC.Zc F 1) (l ∘ₗ GlobalTheory.CompanionTheory.HopfC.HH.mk F 1)
    refine ⟨g, LinearMap.ext fun f => ?_, fun x => LinearMap.congr_fun hg x⟩
    have hmem : MainStatements.Hodge.dn F 0 f ∈ GlobalTheory.CompanionTheory.HopfC.Zc F 1 := LinearMap.mem_ker.mpr (hdd f)
    have h2 : GlobalTheory.CompanionTheory.HopfC.HH.mk F 1 ⟨_, hmem⟩ = 0 :=
      GlobalTheory.CompanionTheory.HopfC.HH.mk_eq_zero.mpr (LinearMap.mem_range.mpr ⟨f, rfl⟩)
    have h3 := LinearMap.congr_fun hg ⟨_, hmem⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h2, map_zero] at h3
    exact h3
  choose l' hl'd hl'z using hext
  have hTc' := fun l => GlobalTheory.CompanionTheory.HopfC.exists_Tc (l' l) (hl'd l)
  choose Tc hTc using hTc'
  have h1 : ∀ x : GlobalTheory.CompanionTheory.HopfC.Zc F 1, (eπ 1).symm (GlobalTheory.CompanionTheory.HopfC.pullH m 1 (GlobalTheory.CompanionTheory.HopfC.HH.mk F 1 x)) =
      GlobalTheory.CompanionTheory.HopfC.HH.mk (MainStatements.Hodge.box F) 1
        (GlobalTheory.CompanionTheory.HopfC.pullZ (MainStatements.Hodge.boxL F) 1 x + GlobalTheory.CompanionTheory.HopfC.pullZ (MainStatements.Hodge.boxR F) 1 x) := by
    intro x
    rw [hsymm, hprim]
    congr 1
  have hτ1 : ∀ x : GlobalTheory.CompanionTheory.HopfC.HH F 1,
      GlobalTheory.CompanionTheory.HopfC.pullH (MainStatements.Hodge.boxE F T₀ ε) 1 ((eπ 1).symm (GlobalTheory.CompanionTheory.HopfC.pullH m 1 x)) = x := by
    intro x
    obtain ⟨x, rfl⟩ := GlobalTheory.CompanionTheory.HopfC.HH.mk_surjective F 1 x
    have hx : MainStatements.Hodge.dn F 1 x.1 = 0 := LinearMap.mem_ker.mp x.2
    obtain ⟨hl0, hr0⟩ := GlobalTheory.T.box_evaluation_pullback_left_right F T₀ ε x.1 hx
    rw [h1 x, GlobalTheory.CompanionTheory.HopfC.pullH_mk]
    congr 1
    apply Subtype.ext
    show MainStatements.Hodge.pulln (MainStatements.Hodge.boxE F T₀ ε) 1 (MainStatements.Hodge.pulln (MainStatements.Hodge.boxL F) 1 x.1 + MainStatements.Hodge.pulln (MainStatements.Hodge.boxR F) 1 x.1) = x.1
    rw [map_add, hl0, hr0, zero_add]
  have hτ2 : ∀ y : GlobalTheory.CompanionTheory.HopfC.HH F 2,
      GlobalTheory.CompanionTheory.HopfC.pullH (MainStatements.Hodge.boxE F T₀ ε) 2 ((eπ 2).symm (GlobalTheory.CompanionTheory.HopfC.pullH m 2 y)) = y :=
    fun y => hc y _ (by rw [← heπ, LinearEquiv.apply_symm_apply])
  refine ⟨GlobalTheory.CompanionTheory.HopfC.HH.mk F 0 ⟨1, by rw [LinearMap.mem_ker, GlobalTheory.CompanionTheory.HopfC.dn_eq, Fin.sum_univ_two]; simp⟩,
    fun n l => Tc l n ∘ₗ (eπ (n + 1)).symm.toLinearMap ∘ₗ GlobalTheory.CompanionTheory.HopfC.pullH m (n + 1),
    fun n => GlobalTheory.CompanionTheory.HopfC.pullH (MainStatements.Hodge.boxE F T₀ ε) n ∘ₗ (eπ n).symm.toLinearMap ∘ₗ GlobalTheory.CompanionTheory.HopfC.pullH m n,
    rfl, ?_, ?_, ?_, ?_, fun x => hτ1 x, fun y => hτ2 y⟩
  · intro x
    obtain ⟨x, rfl⟩ := GlobalTheory.CompanionTheory.HopfC.HH.mk_surjective F 1 x
    rw [GlobalTheory.CompanionTheory.HopfC.Lc_mk]
    exact congrArg (GlobalTheory.CompanionTheory.HopfC.HH.mk F 1) (Subtype.ext (GlobalTheory.CompanionTheory.HopfC.cup1_one x.1))
  · intro l x
    obtain ⟨x, rfl⟩ := GlobalTheory.CompanionTheory.HopfC.HH.mk_surjective F 1 x
    have hx : MainStatements.Hodge.dn F 1 x.1 = 0 := LinearMap.mem_ker.mp x.2
    change Tc l 0 ((eπ 1).symm (GlobalTheory.CompanionTheory.HopfC.pullH m 1 (GlobalTheory.CompanionTheory.HopfC.HH.mk F 1 x))) = _
    rw [h1 x, hTc, ← hl'z l x, ← map_smul]
    congr 1
    exact Subtype.ext (GlobalTheory.CompanionTheory.HopfC.transfer_sum_projections_degree_zero hx (l' l))
  · intro n l x z
    obtain ⟨x, rfl⟩ := GlobalTheory.CompanionTheory.HopfC.HH.mk_surjective F 1 x
    have hx : MainStatements.Hodge.dn F 1 x.1 = 0 := LinearMap.mem_ker.mp x.2
    obtain ⟨w, hw⟩ := GlobalTheory.CompanionTheory.HopfC.HH.mk_surjective (MainStatements.Hodge.box F) (n + 1)
      ((eπ (n + 1)).symm (GlobalTheory.CompanionTheory.HopfC.pullH m (n + 1) z))
    change Tc l (n + 1) ((eπ (n + 1 + 1)).symm (GlobalTheory.CompanionTheory.HopfC.pullH m (n + 1 + 1) (GlobalTheory.CompanionTheory.HopfC.Lc F (n + 1) (GlobalTheory.CompanionTheory.HopfC.HH.mk F 1 x) z))) =
      l (GlobalTheory.CompanionTheory.HopfC.HH.mk F 1 x) • GlobalTheory.CompanionTheory.HopfC.pullH (MainStatements.Hodge.boxE F T₀ ε) (n + 1) ((eπ (n + 1)).symm (GlobalTheory.CompanionTheory.HopfC.pullH m (n + 1) z)) -
        GlobalTheory.CompanionTheory.HopfC.Lc F n (GlobalTheory.CompanionTheory.HopfC.HH.mk F 1 x) (Tc l n ((eπ (n + 1)).symm (GlobalTheory.CompanionTheory.HopfC.pullH m (n + 1) z)))
    rw [hmul, h1 x, ← hw, GlobalTheory.CompanionTheory.HopfC.Lc_mk, hTc, hTc, GlobalTheory.CompanionTheory.HopfC.pullH_mk, GlobalTheory.CompanionTheory.HopfC.Lc_mk, ← hl'z l x,
      ← map_smul, ← map_sub, GlobalTheory.CompanionTheory.HopfC.HH.mk_eq_mk]
    have hΘ1 : (l' l ∘ₗ GlobalTheory.CompanionTheory.HopfC.mulx F x.1) 1 = l' l x.1 := by
      simp [GlobalTheory.CompanionTheory.HopfC.mulx]
    have key := GlobalTheory.CompanionTheory.HopfC.UU_key hR hS T₀ ε (l' l ∘ₗ GlobalTheory.CompanionTheory.HopfC.mulx F x.1) n w
    rw [hΘ1, GlobalTheory.T.unitUniversal_eq_pullback_box_evaluation] at key
    convert key using 1
    change GlobalTheory.CompanionTheory.HopfC.TT F (l' l) (n + 1) (GlobalTheory.CompanionTheory.HopfC.cup1 (MainStatements.Hodge.box F) (n + 1)
        (MainStatements.Hodge.pulln (MainStatements.Hodge.boxL F) 1 x.1 + MainStatements.Hodge.pulln (MainStatements.Hodge.boxR F) 1 x.1) w.1) -
      (l' l x.1 • MainStatements.Hodge.pulln (MainStatements.Hodge.boxE F T₀ ε) (n + 1) w.1 - GlobalTheory.CompanionTheory.HopfC.cup1 F n x.1 (GlobalTheory.CompanionTheory.HopfC.TT F (l' l) n w.1)) = _
    rw [map_add, LinearMap.add_apply, map_add, GlobalTheory.CompanionTheory.HopfC.TT_p hx, GlobalTheory.CompanionTheory.HopfC.TT_q hx]
    abel
  · intro n x z
    change GlobalTheory.CompanionTheory.HopfC.pullH (MainStatements.Hodge.boxE F T₀ ε) (n + 1 + 1) ((eπ (n + 1 + 1)).symm (GlobalTheory.CompanionTheory.HopfC.pullH m (n + 1 + 1) (GlobalTheory.CompanionTheory.HopfC.Lc F (n + 1) x z))) =
      GlobalTheory.CompanionTheory.HopfC.Lc F (n + 1) x (GlobalTheory.CompanionTheory.HopfC.pullH (MainStatements.Hodge.boxE F T₀ ε) (n + 1) ((eπ (n + 1)).symm (GlobalTheory.CompanionTheory.HopfC.pullH m (n + 1) z)))
    rw [hmul, GlobalTheory.CompanionTheory.HopfC.pullH_Lc, hτ1]
end GlobalTheory.CompanionTheory.HopfC
