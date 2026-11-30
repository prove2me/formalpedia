-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.satakeIndep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:36:35.94994+00:00
-- url     : https://prove2.me/submissions/8f0eec77-bd2d-4361-afc0-84f9f77cf49a

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_2b.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwHkApply
import Definitions.hex_ec.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwHkTrace
import Definitions.hex_3f.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwBruhatKO
import Definitions.hex_22.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwFactTorus
import Definitions.hex_96.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwMemIwC
import Definitions.hex_a0.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwHeckePairIwC
import Definitions.hex_0e.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwSatakeIndep
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_c1.hex_ac.Thm_GlobalTheory_SmGL_iwahori_le_KO
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB
import Theorems.hex_9c.hex_67.Thm_GlobalTheory_SmGL_val_diagT
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
import Theorems.hex_cf.hex_93.Thm_UpperTheory_V_AlgebraTools_bruhatKO
import Theorems.hex_82.hex_59.Thm_UpperTheory_V_AlgebraTools_factTorus
import Theorems.hex_9a.hex_af.Thm_UpperTheory_V_AlgebraTools_heckePairIwC
import Theorems.hex_c6.hex_5d.Thm_UpperTheory_V_AlgebraTools_hkApply
import Theorems.hex_c4.hex_b9.Thm_UpperTheory_V_AlgebraTools_hkTrace
import Theorems.hex_29.hex_c9.Thm_UpperTheory_V_AlgebraTools_memIwC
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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


section
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
section SlopeTestRemainingChoices
variable {A G M : Type} [CommRing A] [Group G] [AddCommGroup M] [Module A M]
private theorem double_coset_operator_sum_orbit (ρ : Representation A G M) (K K' : Subgroup G) (x : G) (h : FinOrb K K' x)
    [Fintype (MulAction.orbit K (x : G ⧸ K'))] (v : fixd ρ K') :
    (hk2 ρ K K' x v : M) = ∑ q : MulAction.orbit K (x : G ⧸ K'), ρ (q : G ⧸ K').out v := by
  rw [(hkApply A G M ρ K K' x h).1 v, dc, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
open Classical in
private theorem satInd_trc {I K : Subgroup G} (h : I ≤ K) (hf : FinOrb K I 1) (g y : G) :
    (permRep A I g (trc (permRep A I) K I (permRepBaseCosetVector A I) : MonoidAlgebra A (G ⧸ I))).coeff (y : G ⧸ I) =
      if g⁻¹ * y ∈ K then 1 else 0 := by
  haveI : Fintype (MulAction.orbit K ((1 : G) : G ⧸ I)) := hf.fintype
  have hv : ((trc (permRep A I) K I (permRepBaseCosetVector A I) : fixd (permRep A I) K) : MonoidAlgebra A (G ⧸ I)) =
      ∑ q : MulAction.orbit K ((1 : G) : G ⧸ I), MonoidAlgebra.single (q : G ⧸ I) (1 : A) := by
    rw [trc, double_coset_operator_sum_orbit _ K I 1 hf]
    refine Finset.sum_congr rfl fun q _ => ?_
    show permRep A I _ (MonoidAlgebra.single ((1 : G) : G ⧸ I) 1) = _
    rw [Representation.ofMulAction_single]
    congr 1
    show (((q : G ⧸ I).out * 1 : G) : G ⧸ I) = _
    rw [mul_one, QuotientGroup.out_eq']
  rw [hv, map_sum, MonoidAlgebra.coeff_sum]
  simp only [Representation.ofMulAction_single, MonoidAlgebra.coeff_single, Finsupp.coe_finset_sum,
    Finset.sum_apply, Finsupp.single_apply]
  have key : ∀ q : MulAction.orbit K ((1 : G) : G ⧸ I),
      (g • (q : G ⧸ I) = (y : G ⧸ I)) ↔ (q : G ⧸ I) = ((g⁻¹ * y : G) : G ⧸ I) := by
    intro q
    rw [smul_eq_iff_eq_inv_smul]
    rfl
  simp only [key]
  by_cases hy : g⁻¹ * y ∈ K
  · rw [if_pos hy]
    have hmem : ((g⁻¹ * y : G) : G ⧸ I) ∈ MulAction.orbit K ((1 : G) : G ⧸ I) :=
      MulAction.mem_orbit_iff.2 ⟨⟨g⁻¹ * y, hy⟩, by
        show (((g⁻¹ * y : G) * 1 : G) : G ⧸ I) = _
        rw [mul_one]⟩
    have e2 : ∀ q : MulAction.orbit K ((1 : G) : G ⧸ I),
        (q : G ⧸ I) = ((g⁻¹ * y : G) : G ⧸ I) ↔ q = ⟨_, hmem⟩ :=
      fun q => ⟨fun hq => Subtype.ext hq, fun hq => by rw [hq]⟩
    simp only [e2]
    rw [Finset.sum_ite_eq']
    simp
  · rw [if_neg hy]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [if_neg]
    intro hq
    obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.1 q.2
    have h1 : (((k : G) * 1 : G) : G ⧸ I) = ((g⁻¹ * y : G) : G ⧸ I) := hk.trans hq
    rw [QuotientGroup.eq] at h1
    apply hy
    have := K.mul_mem k.2 (h h1)
    simpa using this
private theorem satInd_abs {I K : Subgroup G} (h : I ≤ K) (hI : HeckePair I) (hf : FinOrb K I 1)
    (e : HkAlg A I) (he : e.1 = inc (permRep A I) h ∘ₗ trc (permRep A I) K I) {ι : Type} (t : ι → G)
    (H : ∀ a b, ∀ i ∈ I, (i * t a)⁻¹ * t b ∈ K → a = b ∧ (i * t a)⁻¹ * t a ∈ I) :
    LinearIndependent A fun a => hT A I (t a) * e := by
  classical
  have key : ∀ a b, (((hT A I (t a) * e).1 (permRepBaseCosetVector A I) : fixd (permRep A I) I) :
      MonoidAlgebra A (G ⧸ I)).coeff ((t b : G) : G ⧸ I) = if a = b then 1 else 0 := by
    intro a b
    haveI : Fintype (MulAction.orbit I ((t a : G) : G ⧸ I)) := (hI (t a)).fintype
    have h1 : (((hT A I (t a) * e).1 (permRepBaseCosetVector A I) : fixd (permRep A I) I) : MonoidAlgebra A (G ⧸ I)) =
        ∑ q : MulAction.orbit I ((t a : G) : G ⧸ I), permRep A I (q : G ⧸ I).out
          ((trc (permRep A I) K I (permRepBaseCosetVector A I) : fixd (permRep A I) K) : MonoidAlgebra A (G ⧸ I)) := by
      show ((hk2 (permRep A I) I I (t a) (e.1 (permRepBaseCosetVector A I)) : fixd (permRep A I) I) :
        MonoidAlgebra A (G ⧸ I)) = _
      rw [double_coset_operator_sum_orbit _ I I (t a) (hI (t a)), he]
      rfl
    rw [h1, MonoidAlgebra.coeff_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
    simp only [satInd_trc h hf]
    have hq : ∀ q : MulAction.orbit I ((t a : G) : G ⧸ I), ((q : G ⧸ I).out⁻¹ * t b ∈ K ↔
        (a = b ∧ q = ⟨((t a : G) : G ⧸ I), MulAction.mem_orbit_self _⟩)) := by
      intro q
      obtain ⟨i, hi⟩ := MulAction.mem_orbit_iff.1 q.2
      have hqi : (((i : G) * t a : G) : G ⧸ I) = (q : G ⧸ I) := hi
      have hout : (((q : G ⧸ I).out : G) : G ⧸ I) = (q : G ⧸ I) := QuotientGroup.out_eq' _
      have hm : ((i : G) * t a)⁻¹ * (q : G ⧸ I).out ∈ I := QuotientGroup.eq.1 (hqi.trans hout.symm)
      constructor
      · intro hK
        have h2 : ((i : G) * t a)⁻¹ * t b ∈ K := by
          have := K.mul_mem (h hm) hK
          simpa [mul_assoc] using this
        obtain ⟨hab, hI'⟩ := H a b i i.2 h2
        refine ⟨hab, Subtype.ext ?_⟩
        show (q : G ⧸ I) = ((t a : G) : G ⧸ I)
        rw [← hqi]
        exact QuotientGroup.eq.2 hI'
      · rintro ⟨rfl, rfl⟩
        have h3 : ((((⟨((t a : G) : G ⧸ I), MulAction.mem_orbit_self _⟩ :
            MulAction.orbit I ((t a : G) : G ⧸ I)) : G ⧸ I).out : G) : G ⧸ I) = ((t a : G) : G ⧸ I) :=
          QuotientGroup.out_eq' _
        exact h (QuotientGroup.eq.1 h3)
    simp only [hq]
    by_cases hab : a = b
    · subst hab
      simp [Finset.sum_ite_eq']
    · simp [hab]
  rw [linearIndependent_iff']
  intro s c hs i hi
  have hc := congrArg (fun z : HkAlg A I => ((z.1 (permRepBaseCosetVector A I) : fixd (permRep A I) I) :
    MonoidAlgebra A (G ⧸ I)).coeff ((t i : G) : G ⧸ I)) hs
  have key2 : ∀ a b, ((((hT A I (t a) : Module.End A (fixd (permRep A I) I)) (e.1 (permRepBaseCosetVector A I))) :
      fixd (permRep A I) I) : MonoidAlgebra A (G ⧸ I)).coeff ((t b : G) : G ⧸ I) = if a = b then 1 else 0 :=
    key
  simp [key2] at hc
  simpa [hi] using hc
end SlopeTestRemainingChoices
private theorem satInd_diag {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {n : ℕ} {x : kˣ} (hx : IsUnif x) {a b : Fin n → ℤ} {u : GL (Fin n) k} (hu : u ∈ unipB k (Fin n))
    (h : (pw x a)⁻¹ * u * pw x b ∈ KO k (Fin n)) : a ≤ b := by
  obtain ⟨p, hp, hpx⟩ := hx
  have hx1 : valuation k (x : k) < 1 := by
    rw [← hpx]
    exact (Valuation.Integer.not_isUnit_iff_valuation_lt_one).1 hp.not_isUnit
  obtain ⟨g, hg⟩ := h
  intro i
  by_contra hlt
  have hlt' : b i < a i := lt_of_not_ge hlt
  have hent : (((pw x a)⁻¹ * u * pw x b : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) i i =
      ((x ^ (b i - a i) : kˣ) : k) := by
    rw [Units.val_mul, Units.val_mul, pw, pw, ← map_inv, val_diagT, val_diagT, Matrix.mul_diagonal,
      Matrix.diagonal_mul, ((mem_unipB k).1 hu).2 i, mul_one, ← Units.val_mul, _root_.zpow_sub, mul_comm]
    rfl
  have hint : valuation k ((((pw x a)⁻¹ * u * pw x b : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) i i) ≤ 1 := by
    rw [← hg]
    exact (g i i).2
  rw [hent] at hint
  obtain ⟨d, hd⟩ : ∃ d : ℕ, a i - b i = (d : ℤ) := ⟨(a i - b i).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hd0 : d ≠ 0 := by omega
  have hone : ((x ^ (b i - a i) : kˣ) : k) * (x : k) ^ d = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← hd, ← _root_.zpow_add]
    simp
  have hv := congrArg (valuation k) hone
  rw [map_one, map_mul, map_pow] at hv
  have hlt1 : valuation k (x : k) ^ d < 1 := pow_lt_one₀ zero_le' hx1 hd0
  have := mul_le_of_le_one_left (zero_le' : (0 : ValueGroupWithZero k) ≤ valuation k (x : k) ^ d) hint
  rw [hv] at this
  exact absurd (this.trans_lt hlt1) (lt_irrefl 1)
private theorem satInd_sep {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {n : ℕ} {x : kˣ} (hx : IsUnif x) (hle : iwC k n ⊤ ≤ KO k (Fin n)) (a b : {a : Fin n → ℤ // Antitone a})
    (i : GL (Fin n) k) (hi : i ∈ iwC k n ⊤) (hK : (i * pw x a.1)⁻¹ * pw x b.1 ∈ KO k (Fin n)) :
    a = b ∧ (i * pw x a.1)⁻¹ * pw x a.1 ∈ iwC k n ⊤ := by
  have hx' := hx
  obtain ⟨p, hp, hpx⟩ := hx'
  have hx1 : valuation k (x : k) < 1 := by
    rw [← hpx]
    exact (Valuation.Integer.not_isUnit_iff_valuation_lt_one).1 hp.not_isUnit
  have hx0 : (0 : ValueGroupWithZero k) < valuation k (x : k) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 x.ne_zero)
  obtain ⟨F, hU, hM, hL, hUI, hLI, hF⟩ := factTorus k n ⊤
  have dom : ∀ c : {a : Fin n → ℤ // Antitone a}, Dom (fun j => x ^ c.1 j) := by
    intro c i j hij
    simp only [Units.val_zpow_eq_zpow_val, map_zpow₀]
    exact zpow_le_zpow_right_of_le_one₀ hx0 hx1.le (c.2 hij)
  have step : ∀ (c d : {a : Fin n → ℤ // Antitone a}) (u m l : GL (Fin n) k),
      u ∈ F.Uf ⊓ iwC k n ⊤ → m ∈ F.Mf ⊓ iwC k n ⊤ → l ∈ F.Lf ⊓ iwC k n ⊤ →
      (pw x c.1)⁻¹ * (u * m * l) * pw x d.1 ∈ KO k (Fin n) →
      (pw x c.1)⁻¹ * u * pw x d.1 ∈ KO k (Fin n) := by
    intro c d u m l hu hm hl hK'
    have h1 : (pw x d.1)⁻¹ * m * pw x d.1 ∈ KO k (Fin n) := hle ((hF _).1 m hm).2
    have h2 : (pw x d.1)⁻¹ * l * pw x d.1 ∈ KO k (Fin n) := hle (((hF _).2 (dom d)).2.2 l hl)
    have e : (pw x c.1)⁻¹ * u * pw x d.1 =
        ((pw x c.1)⁻¹ * (u * m * l) * pw x d.1) * ((pw x d.1)⁻¹ * l * pw x d.1)⁻¹ *
          ((pw x d.1)⁻¹ * m * pw x d.1)⁻¹ := by
      group
    rw [e]
    exact (KO k (Fin n)).mul_mem ((KO k (Fin n)).mul_mem hK' ((KO k (Fin n)).inv_mem h2))
      ((KO k (Fin n)).inv_mem h1)
  obtain ⟨u, hu, m, hm, l, hl, hiu⟩ := F.fact _ ((iwC k n ⊤).inv_mem hi)
  obtain ⟨u', hu', m', hm', l', hl', hiu'⟩ := F.fact _ hi
  have hK1 : (pw x a.1)⁻¹ * (u * m * l) * pw x b.1 ∈ KO k (Fin n) := by
    rw [← hiu]
    simpa [mul_assoc] using hK
  have hK2 : (pw x b.1)⁻¹ * (u' * m' * l') * pw x a.1 ∈ KO k (Fin n) := by
    rw [← hiu']
    have := (KO k (Fin n)).inv_mem hK
    simpa [mul_assoc] using this
  have hUb : ∀ v, v ∈ F.Uf → v ∈ unipB k (Fin n) := fun v hv => hU ▸ hv
  have hab : a.1 ≤ b.1 := satInd_diag hx (hUb u hu.1) (step a b u m l hu hm hl hK1)
  have hba : b.1 ≤ a.1 := satInd_diag hx (hUb u' hu'.1) (step b a u' m' l' hu' hm' hl' hK2)
  obtain rfl : a = b := Subtype.ext (le_antisymm hab hba)
  refine ⟨rfl, ?_⟩
  have hu1 : (pw x a.1)⁻¹ * u * pw x a.1 ∈ KO k (Fin n) := step a a u m l hu hm hl hK1
  have huU : (pw x a.1)⁻¹ * u * pw x a.1 ∈ F.Uf := by
    have := F.M_U _ (F.Mf.inv_mem ((hF _).2 (dom a)).1) u hu.1
    rw [inv_inv] at this
    exact this
  have huI : (pw x a.1)⁻¹ * u * pw x a.1 ∈ iwC k n ⊤ := by
    have hmem : (pw x a.1)⁻¹ * u * pw x a.1 ∈ unipO k n := ⟨hUb _ huU, hu1⟩
    rw [← hUI] at hmem
    exact hmem.2
  have e : (i * pw x a.1)⁻¹ * pw x a.1 =
      ((pw x a.1)⁻¹ * u * pw x a.1) * ((pw x a.1)⁻¹ * m * pw x a.1) * ((pw x a.1)⁻¹ * l * pw x a.1) := by
    rw [_root_.mul_inv_rev, hiu]
    group
  rw [e]
  exact (iwC k n ⊤).mul_mem ((iwC k n ⊤).mul_mem huI ((hF _).1 m hm).2) (((hF _).2 (dom a)).2.2 l hl)
private theorem satInd_gen {A G : Type} [CommRing A] [Group G] {I K : Subgroup G} (h : I ≤ K) (hI : HeckePair I)
    {κ : Type} [Fintype κ] (w : κ → G) (hw : ∀ i, w i ∈ K)
    (hw' : ∀ g ∈ K, ∃! i, ∃ a ∈ I, ∃ b ∈ I, g = a * w i * b) {ι : Type} (t : ι → G)
    (H : ∀ a b, ∀ i ∈ I, (i * t a)⁻¹ * t b ∈ K → a = b ∧ (i * t a)⁻¹ * t a ∈ I) :
    LinearIndependent A fun a => hT A I (t a) * ∑ i, hT A I (w i) := by
  obtain ⟨hf, hsum, -⟩ := hkTrace A G _ (permRep A I) I K h κ w hI hw hw'
  refine satInd_abs h hI hf (∑ i, hT A I (w i)) ?_ t H
  rw [← hsum]
  exact AddSubmonoidClass.coe_finset_sum _ _
end

set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
namespace UpperTheory.V.AlgebraTools
theorem _root_.solution :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (A : Type) [CommRing A] (x : kˣ), IsUnif x → LinearIndependent A fun a : {a : Fin n → ℤ // Antitone a} => hT A (iwC k n ⊤) (pw x a.1) * ∑ w : Equiv.Perm (Fin n), hT A (iwC k n ⊤) (pm k n w) := by
  intro k _ _ _ _ n A _ x hx
  have hIw : iwC k n ⊤ = iwahori k (Fin n) := (memIwC k n ⊤).2.1
  have hle : iwC k n ⊤ ≤ KO k (Fin n) := by
    rw [hIw]
    exact iwahori_le_KO k (Fin n)
  have hbr := bruhatKO k n
  have hw' : ∀ g ∈ KO k (Fin n), ∃! w : Equiv.Perm (Fin n), ∃ a ∈ iwC k n ⊤, ∃ b ∈ iwC k n ⊤,
      g = a * pm k n w * b := by
    rw [hIw]
    exact hbr.2
  have hsep : ∀ (a b : {a : Fin n → ℤ // Antitone a}), ∀ i ∈ iwC k n ⊤,
      (i * pw x a.1)⁻¹ * pw x b.1 ∈ KO k (Fin n) → a = b ∧ (i * pw x a.1)⁻¹ * pw x a.1 ∈ iwC k n ⊤ :=
    fun a b i hi hK => satInd_sep hx hle a b i hi hK
  exact satInd_gen (A := A) (I := iwC k n ⊤) (K := KO k (Fin n)) hle (heckePairIwC k n ⊤).1
    (pm k n) hbr.1 hw' (fun a : {a : Fin n → ℤ // Antitone a} => pw x a.1) hsep
end UpperTheory.V.AlgebraTools
