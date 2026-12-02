-- Prove2me | solution 1 for UpperTheory.V.Odd.atPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:19:04.444223+00:00
-- url     : https://prove2.me/submissions/86bdaeec-e938-4f19-8447-e25a782efa92

import Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
import Definitions.hex_c2.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ShaDecompSign
import Definitions.hex_9f.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ExistsO
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_3f.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_PsiReal
import Definitions.hex_c7.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ChiFacts
import Definitions.hex_40.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ActFacts
import Definitions.hex_13.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ActConj
import Definitions.hex_3b.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_AtPrime
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_70.hex_48.Thm_UpperTheory_V_Base_dvrFacts
import Theorems.hex_c1.hex_b6.Thm_UpperTheory_V_Base_existsO
import Theorems.hex_13.hex_83.Thm_UpperTheory_V_Base_shaDecompSign
import Theorems.hex_b6.hex_d1.Thm_UpperTheory_V_Odd_actConj
import Theorems.hex_33.hex_1f.Thm_UpperTheory_V_Odd_actFacts
import Theorems.hex_39.hex_30.Thm_UpperTheory_V_Odd_chiFacts
import Theorems.hex_fa.hex_58.Thm_UpperTheory_V_Odd_chiOf_unit
import Theorems.hex_d6.hex_29.Thm_UpperTheory_V_Odd_psiReal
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CycInertial.coe_gen
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd
private theorem divE {ι : Type} (T : Finset ι) (m r : ℕ∞) (f : ι → ℕ∞) (g : ι → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hr0 : r ≠ 0) (hr : r ≠ ⊤) (h : m * r ≤ ∑ i ∈ T, f i)
    (hf : ∀ i ∈ T, f i ≠ ⊤ ∧ ((f i).toNat : ℝ) * L ≤ (r.toNat : ℝ) * g i) :
    m ≠ ⊤ ∧ (m.toNat : ℝ) * L ≤ ∑ i ∈ T, g i := by
  have hfe : ∑ i ∈ T, f i = ((∑ i ∈ T, (f i).toNat : ℕ) : ℕ∞) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl (fun i hi => (ENat.coe_toNat (hf i hi).1).symm)
  lift r to ℕ using hr
  have hm : m ≠ ⊤ := by
    rintro rfl
    rw [hfe, ENat.top_mul hr0] at h
    exact ENat.coe_ne_top _ (top_le_iff.1 h)
  lift m to ℕ using hm
  refine ⟨ENat.coe_ne_top _, ?_⟩
  rw [hfe, ← Nat.cast_mul, Nat.cast_le] at h
  simp only [ENat.toNat_coe] at hf ⊢
  have hrpos : (0 : ℝ) < r := by
    have : r ≠ 0 := by exact_mod_cast hr0
    exact_mod_cast Nat.pos_of_ne_zero this
  have h1 : (m : ℝ) * r * L ≤ ∑ i ∈ T, ((f i).toNat : ℝ) * L := by
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ hL
    exact_mod_cast h
  have h2 : ∑ i ∈ T, ((f i).toNat : ℝ) * L ≤ ∑ i ∈ T, (r : ℝ) * g i :=
    Finset.sum_le_sum (fun i hi => (hf i hi).2)
  rw [← Finset.mul_sum] at h2
  have h3 : (r : ℝ) * ((m : ℝ) * L) ≤ (r : ℝ) * ∑ i ∈ T, g i :=
    calc (r : ℝ) * ((m : ℝ) * L) = (m : ℝ) * r * L := by ring
      _ ≤ _ := h1.trans h2
  exact le_of_mul_le_mul_left h3 hrpos
private theorem keyO (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [Algebra ℚ Ω]
    [IsScalarTower ℚ E Ω] [IsAlgClosure ℚ Ω] [IsAlgClosure E Ω] [IsAbelianGalois ℚ E] (l : ℕ) [Fact l.Prime] (O : Type)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
    [HasEnoughRootsOfUnity O (Monoid.exponent (E ≃ₐ[ℚ] E))] (D : LData E Ω l) (e : ℕ) (hl2 : l ≠ 2) (c : E ≃ₐ[ℚ] E)
    (hc : c * c = 1) (hcE : c.toRingEquiv = cE E) (T : Finset ((E ≃ₐ[ℚ] E) →* Oˣ))
    (hT : ∀ ψ, ((ψ c : Oˣ) : O) = (-1) ^ (e + 1) → ψ ∈ T) :
    minusLen D e * eO l O ≤ ∑ ψ ∈ T, psiLen (l := l) Ω e ψ := by
  haveI : Fintype ((E ≃ₐ[ℚ] E) →* Oˣ) := Fintype.ofFinite _
  have key := shaDecompSign ℚ E Ω l O D (e : ℤ) hl2 c ((-1) ^ (e + 1)) hc T (fun ψ h => hT ψ (by simpa using h))
  have hsgn : ((((-1) ^ (e + 1) : ℤˣ) : ℤ) : ℤ_[l]) = (-1) ^ (e + 1) := by simp
  rw [hcE, hsgn] at key
  exact key
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd
namespace UpperTheory.V.Odd
theorem _root_.solution :
    PsiBound → ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (N : ℕ) [NeZero N] (ρ : (ZMod N)ˣ →* (E ≃ₐ[ℚ] E)), IsCycAct Ω N ρ → ∀ (l : ℕ) [Fact l.Prime] (D : LData E Ω l), l ≠ 2 → ¬ l ∣ Module.finrank ℚ E → ∀ e : ℕ, 1 ≤ e → minusLen D e ≠ ⊤ ∧ ∃ T : Finset (DirichletCharacter (PadicAlgCl l) N), (T : Set _) ⊆ charSet (PadicAlgCl l) (parE ρ (e + 1)) ∧ ((minusLen D e).toNat : ℝ) * Real.log l ≤ ∑ χ ∈ T, -Real.log ‖alN (e + 1) χ‖ := by
  classical
  intro hPB E Ω _ _ _ _ _ _ N _ ρ hρ l _ D hl2 hld e he
  obtain ⟨hsurj, hab, -, -, -⟩ := UpperTheory.V.Odd.actFacts E Ω N ρ hρ
  haveI := hab
  obtain ⟨hcE, -⟩ := UpperTheory.V.Odd.actConj E Ω N ρ hρ
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  haveI : IsAlgClosure ℚ Ω := IsAlgClosure.ofAlgebraic ℚ E Ω
  haveI : NeZero (Monoid.exponent (E ≃ₐ[ℚ] E)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨O, hO1, hO2, hO3⟩ := UpperTheory.V.Base.existsO l (Monoid.exponent (E ≃ₐ[ℚ] E))
  haveI := hO1
  haveI := hO2
  haveI := hO3
  haveI := Fintype.ofFinite ((E ≃ₐ[ℚ] E) →* Oˣ)
  obtain ⟨-, -, -, -, -, heO0, heOle, -, -⟩ := UpperTheory.V.Base.dvrFacts l O
  have hc : ρ (-1) * ρ (-1) = 1 := by
    rw [← map_mul]
    simp
  let T : Finset ((E ≃ₐ[ℚ] E) →* Oˣ) :=
    Finset.univ.filter (fun ψ => ((ψ (ρ (-1)) : Oˣ) : O) = (-1) ^ (e + 1))
  have hkey := keyO E Ω l O D e hl2 (ρ (-1)) hc hcE T
    (fun ψ hψ => Finset.mem_filter.2 ⟨Finset.mem_univ _, hψ⟩)
  have hpar : ∀ ψ ∈ T, chiOf ρ ψ (-1) = (-1) ^ (e + 1) := by
    intro ψ hψ
    have hψ' := (Finset.mem_filter.1 hψ).2
    have h1 := chiOf_unit ρ ψ (-1)
    rw [Units.val_neg, Units.val_one] at h1
    rw [h1, hψ']
    simp
  have hfin : eO l O ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top _) heOle
  have hL : 0 ≤ Real.log l := Real.log_nonneg (by exact_mod_cast (Fact.out : l.Prime).one_lt.le)
  obtain ⟨hm, hle⟩ := divE T (minusLen D e) (eO l O) (fun ψ => psiLen (l := l) Ω e ψ)
    (fun ψ => -Real.log ‖alN (e + 1) (chiOf ρ ψ)‖) (Real.log l) hL heO0 hfin hkey
    (fun ψ hψ => UpperTheory.V.Odd.psiReal hPB E Ω N ρ hρ l hl2 hld O e he ψ (hpar ψ hψ))
  refine ⟨hm, T.image (fun ψ => chiOf ρ ψ), ?_, ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨ψ, hψ, rfl⟩
    exact ((UpperTheory.V.Odd.chiFacts E N ρ hsurj l O).2 ψ (e + 1)).1 (hpar ψ hψ)
  · rw [Finset.sum_image (fun x _ y _ h => (UpperTheory.V.Odd.chiFacts E N ρ hsurj l O).1 h)]
    exact hle
end UpperTheory.V.Odd
