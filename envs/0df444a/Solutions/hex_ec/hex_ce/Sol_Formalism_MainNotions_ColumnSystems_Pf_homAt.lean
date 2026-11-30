-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.homAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:48:06.484738+00:00
-- url     : https://prove2.me/submissions/e2c957f7-c9ce-4f29-86f5-5130418f6b9e

import Definitions.hex_8c.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFDefs
import Definitions.hex_87.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SymVarInlFst
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
private theorem isWeightedHomogeneous_rename_chainEmb_of_mem_Pol {K : Type} [CommSemiring K] {N r t : ℕ} (ω : BVar N r t → ℕ)
    (ωL : Fin (N + 1) → ℕ) (h1 : ∀ a c, ω (Sum.inl (a, c)) = ωL a) (dd : Fin N → ℕ)
    (y : MvPolynomial (Fin N × Fin r) K) (hy : y ∈ Pol K r dd) :
    IsWeightedHomogeneous ω (rename (chainEmb N r t) y) (∑ a : Fin N, dd a * ωL a.castSucc) := by
  rw [y.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [rename_monomial]
  apply isWeightedHomogeneous_monomial
  have hdS : ∀ i, multideg d i = dd i := (mem_restrictSupport_iff K).1 hy hd
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (h := fun i c => c • ω i)
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _),
    Finsupp.sum_fintype _ (fun a m => m • ω (chainEmb N r t a)) (fun _ => zero_smul _ _)]
  simp only [chainEmb, h1, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← hdS a, multideg, Finset.sum_mul]
private theorem isWeightedHomogeneous_of_mem_restrictSupport_xiVar {K : Type} [CommSemiring K] {N r t : ℕ} (ω : BVar N r t → ℕ)
    (ωL : Fin (N + 1) → ℕ) (h1 : ∀ a c, ω (Sum.inl (a, c)) = ωL a) (B : ℕ)
    (g : MvPolynomial (BVar N r t) K)
    (hg : g ∈ restrictSupport K {m : BVar N r t →₀ ℕ |
      (∀ v ∈ m.support, ∃ c, v = xiVar N r t c) ∧ ∑ c : Fin r, m (xiVar N r t c) = B}) :
    IsWeightedHomogeneous ω g (B * ωL (Fin.last N)) := by
  classical
  rw [g.as_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  apply isWeightedHomogeneous_monomial
  obtain ⟨hsupp, hsum⟩ := (mem_restrictSupport_iff K).1 hg hd
  rw [Finsupp.weight_apply, ← hsum, Finset.sum_mul, Finsupp.sum]
  have hv : ∀ v ∈ d.support, d v • ω v = d v * ωL (Fin.last N) := by
    intro v hv
    obtain ⟨c, rfl⟩ := hsupp v hv
    simp [xiVar, h1]
  rw [Finset.sum_congr rfl hv]
  have hinj : Function.Injective (xiVar N r t) := fun a b h => by simpa [xiVar] using h
  rw [← Finset.sum_image (f := fun v => d v * ωL (Fin.last N)) (fun a _ b _ h => hinj h)]
  apply Finset.sum_subset
  · intro v hv
    obtain ⟨c, rfl⟩ := hsupp v hv
    exact Finset.mem_image_of_mem _ (Finset.mem_univ c)
  · intro v _ hv
    simp at hv
    simp [hv]
private theorem sum_deg_sub_mul_add_eq_sum_deg_mul {s t : ℕ} (u : Fin t → Fin s) (hu : Function.Injective u)
    (deg : Fin (2 * s + 1) → ℕ) (jj : Fin t → ℕ) (jp : ℕ) (f : Fin (2 * s + 1 + 1) → ℕ)
    (hj : ∀ i (a : Fin (2 * s + 1)), ((a : ℕ) = 2 * u i ∨ (a : ℕ) = 2 * u i + 1) → jj i ≤ deg a)
    (hjp : ∀ a : Fin (2 * s + 1), (a : ℕ) = 2 * s → jp ≤ deg a) :
    ∑ i, jj i * (f (finPos (2 * s + 1) (2 * u i)) + f (finPos (2 * s + 1) (2 * u i + 1))) +
      jp * f (⟨2 * s, by omega⟩ : Fin (2 * s + 1)).castSucc +
      ∑ a : Fin (2 * s + 1), ((deg a - ∑ i, if (a : ℕ) = 2 * u i ∨ (a : ℕ) = 2 * u i + 1 then jj i else 0) -
        if a = ⟨2 * s, by omega⟩ then jp else 0) * f a.castSucc =
    ∑ a : Fin (2 * s + 1), deg a * f a.castSucc := by
  set corr : Fin (2 * s + 1) → ℕ :=
    fun a => ∑ i, if (a : ℕ) = 2 * u i ∨ (a : ℕ) = 2 * u i + 1 then jj i else 0 with hcorr
  have hc : ∀ a, corr a ≤ deg a ∧ ((a : ℕ) = 2 * s → corr a = 0) := by
    intro a
    by_cases hex : ∃ i, (a : ℕ) = 2 * u i ∨ (a : ℕ) = 2 * u i + 1
    · obtain ⟨i, hi⟩ := hex
      have hsum : corr a = jj i := by
        simp only [hcorr]
        rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro i' _ hne
          rw [if_neg]
          intro h'
          apply hne
          apply hu
          apply Fin.ext
          omega
        · simp
      have hlt := (u i).isLt
      refine ⟨by rw [hsum]; exact hj i a hi, fun h2 => by omega⟩
    · push_neg at hex
      have h0 : corr a = 0 := Finset.sum_eq_zero fun i _ => if_neg (by have := hex i; omega)
      exact ⟨by rw [h0]; exact Nat.zero_le _, fun _ => h0⟩
  have hsplit : ∀ a, deg a = ((deg a - corr a) - if a = ⟨2 * s, by omega⟩ then jp else 0) + corr a +
      (if a = ⟨2 * s, by omega⟩ then jp else 0) := by
    intro a
    obtain ⟨h1, h2⟩ := hc a
    split_ifs with ha
    · have ha' : (a : ℕ) = 2 * s := by rw [ha]
      have h3 := h2 ha'
      have h4 := hjp a ha'
      omega
    · omega
  have hfold : ∑ a : Fin (2 * s + 1), corr a * f a.castSucc =
      ∑ i, jj i * (f (finPos (2 * s + 1) (2 * u i)) + f (finPos (2 * s + 1) (2 * u i + 1))) := by
    simp only [hcorr, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := (u i).isLt
    have hz : ∀ a : Fin (2 * s + 1), a ≠ ⟨2 * u i, by omega⟩ ∧ a ≠ ⟨2 * u i + 1, by omega⟩ →
        (if (a : ℕ) = 2 * u i ∨ (a : ℕ) = 2 * u i + 1 then jj i else 0) * f a.castSucc = 0 := by
      rintro a ⟨ha1, ha2⟩
      rw [if_neg, zero_mul]
      rw [Ne, Fin.ext_iff] at ha1 ha2
      simp only at ha1 ha2
      omega
    rw [Fintype.sum_eq_add _ _ (by rw [Ne, Fin.ext_iff]; simp) hz]
    have e1 : finPos (2 * s + 1) (2 * u i) = (⟨2 * u i, by omega⟩ : Fin (2 * s + 1)).castSucc := by
      apply Fin.ext
      simp [finPos] <;> omega
    have e2 : finPos (2 * s + 1) (2 * u i + 1) =
        (⟨2 * u i + 1, by omega⟩ : Fin (2 * s + 1)).castSucc := by
      apply Fin.ext
      simp [finPos] <;> omega
    rw [e1, e2, mul_add]
    congr 1 <;> simp
  have hjp' : ∑ a : Fin (2 * s + 1), (if a = ⟨2 * s, by omega⟩ then jp else 0) * f a.castSucc =
      jp * f (⟨2 * s, by omega⟩ : Fin (2 * s + 1)).castSucc := by
    simp [ite_mul]
  rw [← hfold, ← hjp', ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [hsplit a]
  ring
end Formalism.MainNotions.ColumnSystems.Pf
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ) : HomAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by
  intro X _ O _ _ _ _ _ j b _ mm u hu μ hμ ω ωL hbal
  obtain ⟨h1, h2, h3⟩ := hbal
  set W := OmB X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) b ω ωL with hW
  have hgen : ∀ (jj : Fin (bD C0 CE1 CE2 X j mm b).T.t → ℕ) (jp : ℕ),
      (bD C0 CE1 CE2 X j mm b).LevelOK jj jp →
      ∀ z ∈ BlockData.gens O (bD C0 CE1 CE2 X j mm b) jj jp, IsWeightedHomogeneous ω z W := by
    intro jj jp hok z hz
    obtain ⟨y, hy, g, hg, rfl⟩ := hz
    have hE : ∀ i : Fin (X.seg C0 CE1 CE2 j).t,
        IsWeightedHomogeneous ω (BlockData.Ehat (r := X.m) O (bD C0 CE1 CE2 X j mm b) i)
          (ωL (finPos (2 * segS X.TT j + 1) (2 * ↑(uTop (X.seg C0 CE1 CE2 j) i))) +
            ωL (finPos (2 * segS X.TT j + 1) (2 * ↑(uTop (X.seg C0 CE1 CE2 j) i) + 1))) := by
      intro i
      refine IsWeightedHomogeneous.add ?_ ?_
      · rw [← h2 i]
        exact (isWeightedHomogeneous_X _ ω _).mul (isWeightedHomogeneous_X _ ω _)
      · refine IsWeightedHomogeneous.sum _ _ _ fun c _ => ?_
        have hX := (isWeightedHomogeneous_X (KK O) ω
          (Sum.inl (finPos (2 * segS X.TT j + 1) (2 * ↑(uTop (X.seg C0 CE1 CE2 j) i)), c))).mul
          (isWeightedHomogeneous_X (KK O) ω
          (Sum.inl (finPos (2 * segS X.TT j + 1) (2 * ↑(uTop (X.seg C0 CE1 CE2 j) i) + 1), c)))
        rw [h1, h1] at hX
        exact hX
    have hEp : IsWeightedHomogeneous ω (BlockData.Eplus (r := X.m) O (bD C0 CE1 CE2 X j mm b))
        (ωL (⟨2 * segS X.TT j, by omega⟩ : Fin (2 * segS X.TT j + 1)).castSucc +
          ωL (Fin.last (2 * segS X.TT j + 1))) := by
      refine IsWeightedHomogeneous.add ?_ ?_
      · rw [← h3]
        exact (isWeightedHomogeneous_X _ ω _).mul (isWeightedHomogeneous_X _ ω _)
      · refine IsWeightedHomogeneous.sum _ _ _ fun c _ => ?_
        have hX := (isWeightedHomogeneous_X (KK O) ω
          (Sum.inl ((⟨2 * segS X.TT j, by omega⟩ : Fin (2 * segS X.TT j + 1)).castSucc, c))).mul
          (isWeightedHomogeneous_X (KK O) ω (Sum.inl (Fin.last (2 * segS X.TT j + 1), c)))
        rw [h1, h1] at hX
        exact hX
    have hyP : y ∈ Pol (KK O) X.m ((bD C0 CE1 CE2 X j mm b).lettersAt jj jp).deg :=
      (Submodule.mem_inf.1 (Submodule.mem_inf.1 hy).1).1
    have hY := isWeightedHomogeneous_rename_chainEmb_of_mem_Pol ω ωL h1 _ y hyP
    have hG := isWeightedHomogeneous_of_mem_restrictSupport_xiVar ω ωL h1 _ g (Submodule.mem_inf.1 hg).1
    have hP1 := IsWeightedHomogeneous.prod Finset.univ
      (fun i => BlockData.Ehat (r := X.m) O (bD C0 CE1 CE2 X j mm b) i ^ jj i) _ fun i _ => (hE i).pow (jj i)
    have hP3 := IsWeightedHomogeneous.prod Finset.univ
      (fun i : Fin (X.seg C0 CE1 CE2 j).t => (MvPolynomial.X (scalZ (2 * segS X.TT j + 1) X.m (X.seg C0 CE1 CE2 j).t i.castSucc) :
        MvPolynomial (BV C0 CE1 CE2 X j) (KK O)) ^ (bD C0 CE1 CE2 X j mm b).T.z i) _
      fun i _ => (isWeightedHomogeneous_X (KK O) ω _).pow _
    have hP4 := (isWeightedHomogeneous_X (KK O) ω
      (scalZ (2 * segS X.TT j + 1) X.m (X.seg C0 CE1 CE2 j).t (Fin.last _))).pow (bD C0 CE1 CE2 X j mm b).zPlus
    have key := ((((hP1.mul (hEp.pow jp)).mul hP3).mul hP4).mul hY).mul hG
    intro d hd
    refine (key hd).trans ?_
    have hinj : Function.Injective (uTop (X.seg C0 CE1 CE2 j)) := by
      intro l1 l2 h
      apply Fin.ext
      have := congrArg Fin.val h
      simp only [uTop] at this
      omega
    have hj : ∀ i (a : Fin (2 * segS X.TT j + 1)),
        ((a : ℕ) = 2 * ↑(uTop (X.seg C0 CE1 CE2 j) i) ∨ (a : ℕ) = 2 * ↑(uTop (X.seg C0 CE1 CE2 j) i) + 1) →
        jj i ≤ (segChain X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) b).deg a := by
      intro i a ha
      have hlt := a.isLt
      obtain ⟨k1, k2⟩ := hok.1 i
      rcases ha with ha | ha
      · have e : (bD C0 CE1 CE2 X j mm b).letterAt ((bD C0 CE1 CE2 X j mm b).T.pos i) = a :=
          Fin.ext (show min (2 * (uTop (X.seg C0 CE1 CE2 j) i : ℕ)) (2 * segS X.TT j + 1 - 1) = (a : ℕ) by omega)
        rw [e] at k1
        exact k1
      · have e : (bD C0 CE1 CE2 X j mm b).letterAt ((bD C0 CE1 CE2 X j mm b).T.pos i + 1) = a :=
          Fin.ext (show min (2 * (uTop (X.seg C0 CE1 CE2 j) i : ℕ) + 1) (2 * segS X.TT j + 1 - 1) = (a : ℕ) by
            omega)
        rw [e] at k2
        exact k2
    have hjp : ∀ a : Fin (2 * segS X.TT j + 1), (a : ℕ) = 2 * segS X.TT j →
        jp ≤ (segChain X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) b).deg a := by
      intro a ha
      have e : a = (bD C0 CE1 CE2 X j mm b).uPos := Fin.ext ha
      rw [e]
      exact (le_min_iff.1 hok.2).1
    have hR := sum_deg_sub_mul_add_eq_sum_deg_mul (uTop (X.seg C0 CE1 CE2 j)) hinj
      (segChain X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) b).deg jj jp ωL hj hjp
    have hR' : ∑ i : Fin (bD C0 CE1 CE2 X j mm b).T.t,
          jj i * (ωL (finPos (2 * segS X.TT j + 1) (2 * ↑(uTop (X.seg C0 CE1 CE2 j) i))) +
            ωL (finPos (2 * segS X.TT j + 1) (2 * ↑(uTop (X.seg C0 CE1 CE2 j) i) + 1))) +
        jp * ωL (⟨2 * segS X.TT j, by omega⟩ : Fin (2 * segS X.TT j + 1)).castSucc +
        ∑ a : Fin (2 * segS X.TT j + 1), ((bD C0 CE1 CE2 X j mm b).lettersAt jj jp).deg a * ωL a.castSucc =
        ∑ a : Fin (2 * segS X.TT j + 1),
          (segChain X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) b).deg a * ωL a.castSucc := hR
    obtain ⟨k, hk⟩ : ∃ k, (X.seg C0 CE1 CE2 j).bPlus = jp + k :=
      ⟨_, (Nat.add_sub_of_le (le_min_iff.1 hok.2).2).symm⟩
    have hk' : (bD C0 CE1 CE2 X j mm b).B - jp = k := by
      show (X.seg C0 CE1 CE2 j).bPlus - jp = k
      omega
    have hZ : ∑ i : Fin (X.seg C0 CE1 CE2 j).t,
        (bD C0 CE1 CE2 X j mm b).T.z i * ω (scalZ (2 * segS X.TT j + 1) X.m (X.seg C0 CE1 CE2 j).t i.castSucc) =
        ∑ l : Fin (X.seg C0 CE1 CE2 j).t,
          (coarseA X.p (X.seg C0 CE1 CE2 j) b (uTop (X.seg C0 CE1 CE2 j) l) - b.o (uTop (X.seg C0 CE1 CE2 j) l)) *
            ω (Sum.inr (l.castSucc, false)) := rfl
    have hzP : (bD C0 CE1 CE2 X j mm b).zPlus *
        ω (scalZ (2 * segS X.TT j + 1) X.m (X.seg C0 CE1 CE2 j).t (Fin.last (X.seg C0 CE1 CE2 j).t)) =
        (segAPlus X.TT X.aT j - b.oPlus) * ω (Sum.inr (Fin.last (X.seg C0 CE1 CE2 j).t, false)) := rfl
    simp only [smul_eq_mul]
    rw [hk', hW, hZ, hzP]
    unfold OmB
    rw [← hR', hk]
    ring
  have hS : sszB O C0 CE1 CE2 X j mm b ≤
      (weightedHomogeneousSubmodule (KK O) ω W).restrictScalars O := by
    refine Submodule.span_le.2 ?_
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨jj, jp, hok, hz⟩ := hz
    exact (mem_weightedHomogeneousSubmodule _ _ _ _).2 (hgen jj jp hok z hz)
  have hu' : u ∈ weightedHomogeneousSubmodule (KK O) ω W := by
    refine Submodule.span_le.2 ?_ hu
    intro z hz
    exact hS hz
  have hc := ((mem_weightedHomogeneousSubmodule _ _ _ _).1 hu') (mem_support_iff.1 hμ)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun i c => c • ω i) (fun _ => zero_smul _ _)] at hc
  simpa [smul_eq_mul] using hc
end Formalism.MainNotions.ColumnSystems.Pf
