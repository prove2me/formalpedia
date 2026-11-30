-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2E.filtration_quotient_finiteDimensional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:40:23.388185+00:00
-- url     : https://prove2.me/submissions/55c7758a-7cdb-4ec7-9110-33cb6ba11dfc

import Definitions.hex_65.hex_b2.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemZeroSubCoe
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_c2.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationQuotientFiniteDimensional
import Theorems.hex_43.hex_95.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_Step2E_filtrationLevel_antitone
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2E
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.N.Pv.LocalLengthBound TensorProduct
open Formalism.MainNotions.CrystallineLiftingInputs (DL)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2E
theorem _root_.solution [NeZero n] (hD : Sh.FilDim W) {d : ℕ} {T₁ T₂ : LocLat G Qp LL O}
    {F : LatHom T₁.L T₂.L} {b : ZMod n → ℕ} {S η m : ℕ} (hDq : DdREqDcris PD LL)
    (hS : SetCS W d T₁ T₂ F b S η m) (i : ZMod n) :
    FiniteDimensional LL ↥((Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 (-(η : ℤ))).map
        (Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 0).mkQ) ∧
      finrank LL ↥((Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 (-(η : ℤ))).map
        (Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 0).mkQ) ≤ m := by
  obtain ⟨hA, -, -, -, -, ⟨-, hcr, -⟩, -, hm, -, -⟩ := hS

  let e : K₀ ≃ₐ[Qp] K := AlgEquiv.ofBijective (IsScalarTower.toAlgHom Qp K₀ K) hA.1
  let τ : K →ₐ[Qp] LL := (W.emb i).comp e.symm.toAlgHom
  have hτ' : τ.comp (IsScalarTower.toAlgHom Qp K₀ K) = W.emb i := by
    ext x
    exact congrArg (W.emb i) (e.symm_apply_apply x)
  have hτ : Formalism.MainNotions.LiftingTheory.Over W τ i := hτ'
  obtain ⟨-, hdiff⟩ := hD hA T₂ hcr i τ hτ
  obtain ⟨hfinE, -, hFR⟩ := (hDq hA.1 T₂.V T₂.ρ hcr).2 τ
  haveI := hfinE

  have hle : ∀ a : ℤ, Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 a ≤ DdRE PD T₂.ρ τ := by
    intro a
    have h1 : Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 a = FildR PD T₂.ρ τ a := by
      rw [hFR a, hτ']
      unfold Formalism.MainNotions.WachCoordinates.FilLev
      rw [Nat.cast_zero, sub_zero, pow_zero]
      congr 1
      exact Submodule.map_id _
    rw [h1]
    exact inf_le_left
  have hfin : ∀ a : ℤ, FiniteDimensional LL (Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 a) := fun a =>
    Module.Finite.of_injective (Submodule.inclusion (hle a)) (Submodule.inclusion_injective (hle a))
  haveI := hfin (-(η : ℤ))
  haveI := hfin 0
  have h0E : Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 0 ≤ Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 (-(η : ℤ)) :=
    filtrationLevel_antitone W T₂ i (by omega)
  let g := (Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 0).mkQ ∘ₗ (Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 (-(η : ℤ))).subtype
  have hrange : (Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 (-(η : ℤ))).map (Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 0).mkQ =
      LinearMap.range g := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hker : LinearMap.ker g =
      (Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 0).comap (Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 (-(η : ℤ))).subtype := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [hker, (Submodule.comapSubtypeEquivOfLe h0E).finrank_eq] at hrn
  have h1 : Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 ((η : ℤ) + 1) ≤ Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 0 :=
    filtrationLevel_antitone W T₂ i (by omega)
  have hmono : finrank LL ↥(Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 ((η : ℤ) + 1)) ≤
      finrank LL ↥(Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 0) := by
    rw [← (Submodule.comapSubtypeEquivOfLe h1).finrank_eq]
    exact Submodule.finrank_le _
  have hsum := hdiff (-(η : ℤ)) ((η : ℤ) + 1) (by omega)
  have hIco : Finset.Ico (-(η : ℤ)) ((η : ℤ) + 1) = Finset.Icc (-(η : ℤ)) (η : ℤ) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hIco] at hsum
  have hmm := hm i τ hτ
  rw [hrange]
  refine ⟨inferInstance, ?_⟩
  omega
end Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2E
