-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.integral_coordinate_of_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:42:51.200008+00:00
-- url     : https://prove2.me/submissions/010da55c-33a6-48b1-9d5d-c9f16e9b4c70

import Mathlib
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_ff.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLevEq
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_72.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSDivMem
import Definitions.hex_1e.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_GammaLevelsExpansion
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_H2Bound
import Definitions.hex_b1.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentMemInvariantsLetter
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.WachCoordinates Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {LL O : Type} [Field LL] [CommRing O] [Algebra O LL] [IsDomain O]
  [IsPrincipalIdealRing O] [IsFractionRing O LL]
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (hinj : Function.Injective (algebraMap O LL)) {Q : Type} [AddCommGroup Q]
    [Module LL Q] {N : ℕ} (lam : Fin N → Q) (vbar : Q) (Rm R₀ : ℕ) (hR₀ : R₀ < Rm)
    (P : ℕ → LL) (hP : P R₀ ≠ 0) (cc : ℕ → Fin N → LL)
    (hrel : ∀ R < Rm, P R • vbar = ∑ k, cc R k • lam k) (L : LL)
    (hSL : ∀ (mm : Fin N → O) (θ : LL), (∀ R < Rm, ∑ k, algebraMap O LL (mm k) * cc R k = θ * P R) →
      ∃ o : O, algebraMap O LL o = L * θ) :
    ∃ o : Fin N → O, L • vbar = ∑ k, algebraMap O LL (o k) • lam k := by
  letI : Module O Q := Module.compHom Q (algebraMap O LL)
  have hsm : ∀ (a : O) (x : Q), a • x = algebraMap O LL a • x := fun _ _ => rfl
  haveI : IsScalarTower O LL Q := ⟨fun a b x => by rw [hsm, Algebra.smul_def, mul_smul]⟩
  haveI : NoZeroSMulDivisors O Q := ⟨fun {a x} h => by
    rw [hsm] at h
    rcases smul_eq_zero.mp h with h | h
    · exact Or.inl (hinj (by rw [h, map_zero]))
    · exact Or.inr h⟩
  set M' : Submodule O Q := Submodule.span O (Set.range lam) with hM'
  haveI : Module.Finite O M' := Module.Finite.span_of_finite O (Set.finite_range lam)
  haveI : Module.Free O M' := Module.free_of_finite_type_torsion_free'
  set bas := Module.Free.chooseBasis O M' with hbas
  set ι := Module.Free.ChooseBasisIndex O M'

  have hind : ∀ β : ι → LL, ∑ j, β j • ((bas j : M') : Q) = 0 → ∀ j, β j = 0 := by
    intro β hβ
    obtain ⟨⟨dn, hdn⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O)
      (Finset.univ.image β)
    have hint : ∀ j, ∃ o : O, algebraMap O LL o = algebraMap O LL dn * β j := by
      intro j
      obtain ⟨o, ho⟩ := hd (β j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      exact ⟨o, by rw [ho, Algebra.smul_def]⟩
    choose o ho using hint
    have h1 : ∑ j, o j • bas j = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero, hsm, ho, mul_smul]
      rw [← Finset.smul_sum, hβ, smul_zero]
    have h2 := (Fintype.linearIndependent_iff.mp bas.linearIndependent) o h1
    have hdn0 : algebraMap O LL dn ≠ 0 := by
      intro h
      exact nonZeroDivisors.ne_zero hdn (hinj (by rw [h, map_zero]))
    intro j
    have := ho j
    rw [h2 j, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hdn0

  have hlamM : ∀ k, lam k ∈ M' := fun k => Submodule.subset_span ⟨k, rfl⟩
  set mm : Fin N → ι → O := fun k j => bas.repr ⟨lam k, hlamM k⟩ j with hmm
  have hlam : ∀ k, lam k = ∑ j, algebraMap O LL (mm k j) • ((bas j : M') : Q) := by
    intro k
    have := congrArg (fun x : M' => (x : Q)) (bas.sum_repr ⟨lam k, hlamM k⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, hsm] at this
    exact this.symm

  have hcoord : ∀ R < Rm, ∀ vv : ι → LL, vbar = ∑ j, vv j • ((bas j : M') : Q) →
      ∀ j, P R * vv j = ∑ k, cc R k * algebraMap O LL (mm k j) := by
    intro R hR vv hv
    have h1 := hrel R hR
    simp only [hlam, Finset.smul_sum, smul_smul, hv] at h1
    rw [Finset.sum_comm] at h1
    have h2 : ∑ j, (P R * vv j - ∑ k, cc R k * algebraMap O LL (mm k j)) • ((bas j : M') : Q) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, smul_smul]
      rw [sub_eq_zero, h1]
    intro j
    exact sub_eq_zero.mp (hind _ h2 j)

  set vv : ι → LL := fun j => (P R₀)⁻¹ * ∑ k, cc R₀ k * algebraMap O LL (mm k j) with hvv
  have hv : vbar = ∑ j, vv j • ((bas j : M') : Q) := by
    have h1 := hrel R₀ hR₀
    have h2 : vbar = (P R₀)⁻¹ • ∑ k, cc R₀ k • lam k := by rw [← h1, inv_smul_smul₀ hP]
    rw [h2]
    simp only [hlam, Finset.smul_sum, smul_smul, hvv]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_smul]

  have hoj : ∀ j, ∃ o : O, algebraMap O LL o = L * vv j := by
    intro j
    refine hSL (fun k => mm k j) (vv j) fun R hR => ?_
    rw [mul_comm (vv j), hcoord R hR vv hv j]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  choose oj hoj using hoj
  have hmem : L • vbar ∈ M' := by
    have : L • vbar = ((∑ j, oj j • bas j : M') : Q) := by
      rw [hv, Finset.smul_sum]
      simp only [Submodule.coe_sum, Submodule.coe_smul, hsm, hoj, smul_smul]
    rw [this]
    exact Subtype.prop _
  obtain ⟨o, ho⟩ := (Submodule.mem_span_range_iff_exists_fun O).mp hmem
  exact ⟨o, by rw [← ho]; rfl⟩
end Formalism.MainNotions.N.Pv.LocalLengthBound
