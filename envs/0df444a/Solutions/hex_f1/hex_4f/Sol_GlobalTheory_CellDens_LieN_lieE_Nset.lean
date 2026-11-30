-- Prove2me | solution 1 for GlobalTheory.CellDens.LieN.lieE_Nset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:19:31.24114+00:00
-- url     : https://prove2.me/submissions/fd7077ee-bf98-46d0-9fa7-879e7f9476ab

import Mathlib
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_a1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalBlockUnitriangularFlag
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_64.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieEntriesUnipotentBesselNCharacterization
import Theorems.hex_aa.hex_9e.Thm_GlobalTheory_CellDens_LieN_Cond_smul
import Theorems.hex_0d.hex_30.Thm_GlobalTheory_CellDens_LieN_Cond_add
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5c.hex_99.Thm_Formalism_QuantumDeterminants_GBasic_Hpk_sq
import Theorems.hex_0b.hex_2d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_nset_iff
import Theorems.hex_81.hex_db.Thm_GlobalTheory_CellDens_nset_block_unitriangular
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
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.CellDens
open scoped InnerProductSpace ENNReal Nat
noncomputable section
namespace GlobalTheory.CellDens.LieN
open MeasureTheory Matrix Filter Topology in
open scoped InnerProductSpace ENNReal Nat in
private lemma unrealify_eq_of_realifyFun_coords {m : ℕ} (x : EuclideanSpace ℝ (Fin m × Fin m × Bool))
    (X : Matrix (Fin m) (Fin m) ℂ) (hx : ∀ p, x.ofLp p = _root_.Formalism.MainNotions.S.realifyFun X p) : _root_.Formalism.MainNotions.S.unrealify x = X := by
  ext i j
  apply Complex.ext <;> simp [_root_.Formalism.MainNotions.S.unrealify, hx, _root_.Formalism.MainNotions.S.realifyFun]
open MeasureTheory Matrix Filter Topology in
open scoped InnerProductSpace ENNReal Nat in
private lemma tendsto_inv_smul_exp_smul_sub_one {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) :
    Tendsto (fun t : ℝ => t⁻¹ • (NormedSpace.exp ((t : ℂ) • X) - 1)) (𝓝[≠] 0) (𝓝 X) := by
  letI : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedAlgebra
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  rw [hasDerivAt_iff_tendsto_slope] at h
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  refine h.congr' ?_
  filter_upwards with t
  simp [slope, Complex.coe_smul]
  rfl
open MeasureTheory Matrix Filter Topology in
open scoped InnerProductSpace ENNReal Nat in
private lemma lieNCond_of_exp_smul_mem_Nset {k r : ℕ}
    (X : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
    (hX : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • X) ∈ _root_.Formalism.QuantumDeterminants.Nset k r) :
    _root_.GlobalTheory.CellDens.LieN.Cond k r X := by
  have hD := tendsto_inv_smul_exp_smul_sub_one X
  refine ⟨?_, fun i j h => ?_⟩
  · have hg : Tendsto (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X)) (𝓝[≠] 0) (𝓝 1) := by
      have h0 : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have h1 := (h0.smul hD).const_add 1
      rw [zero_smul, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [smul_smul, mul_inv_cancel₀ (show t ≠ 0 from ht), one_smul, add_sub_cancel]
    have hE : Tendsto (fun t : ℝ => (t⁻¹ • (NormedSpace.exp ((t : ℂ) • X) - 1))ᴴ * _root_.Formalism.QuantumDeterminants.Hpk k r *
        NormedSpace.exp ((t : ℂ) • X) + _root_.Formalism.QuantumDeterminants.Hpk k r * (t⁻¹ • (NormedSpace.exp ((t : ℂ) • X) - 1)))
        (𝓝[≠] 0) (𝓝 (Xᴴ * _root_.Formalism.QuantumDeterminants.Hpk k r * 1 + _root_.Formalism.QuantumDeterminants.Hpk k r * X)) :=
      ((((continuous_id.matrix_conjTranspose).tendsto X).comp hD).mul_const (_root_.Formalism.QuantumDeterminants.Hpk k r)
        |>.mul hg).add (hD.const_mul (_root_.Formalism.QuantumDeterminants.Hpk k r))
    have hzero : ∀ t : ℝ, (t⁻¹ • (NormedSpace.exp ((t : ℂ) • X) - 1))ᴴ * _root_.Formalism.QuantumDeterminants.Hpk k r *
        NormedSpace.exp ((t : ℂ) • X) + _root_.Formalism.QuantumDeterminants.Hpk k r * (t⁻¹ • (NormedSpace.exp ((t : ℂ) • X) - 1))
        = 0 := by
      intro t
      have hu : (NormedSpace.exp ((t : ℂ) • X))ᴴ * _root_.Formalism.QuantumDeterminants.Hpk k r * NormedSpace.exp ((t : ℂ) • X)
          = _root_.Formalism.QuantumDeterminants.Hpk k r := ((_root_.Formalism.QuantumDeterminants.WeylGroupFacts.nset_iff _).1 (hX t)).1
      have e : (NormedSpace.exp ((t : ℂ) • X) - 1)ᴴ * _root_.Formalism.QuantumDeterminants.Hpk k r * NormedSpace.exp ((t : ℂ) • X)
          + _root_.Formalism.QuantumDeterminants.Hpk k r * (NormedSpace.exp ((t : ℂ) • X) - 1) = 0 := by
        rw [conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, hu,
          Matrix.one_mul, Matrix.mul_one]
        abel
      rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        ← smul_add, e, smul_zero]
    have hlim := tendsto_nhds_unique hE (by simp only [hzero]; exact tendsto_const_nhds)
    simpa [Matrix.mul_one] using hlim
  · have hE : Tendsto (fun t : ℝ => (t⁻¹ • (NormedSpace.exp ((t : ℂ) • X) - 1)) i j) (𝓝[≠] 0)
        (𝓝 (X i j)) := ((continuous_id.matrix_elem i j).tendsto X).comp hD
    have hz : ∀ t : ℝ, (t⁻¹ • (NormedSpace.exp ((t : ℂ) • X) - 1)) i j = 0 := by
      intro t
      have he := _root_.GlobalTheory.CellDens.nset_block_unitriangular k r _ (hX t) i j h
      rw [Matrix.smul_apply, Matrix.sub_apply, he]
      simp
    exact tendsto_nhds_unique hE (by simp only [hz]; exact tendsto_const_nhds)
open MeasureTheory Matrix Filter Topology in
open scoped InnerProductSpace ENNReal Nat in
private lemma unrealify_zero_flag_measures {m : ℕ} :
    _root_.Formalism.MainNotions.S.unrealify (0 : EuclideanSpace ℝ (Fin m × Fin m × Bool)) = 0 := by
  ext i j
  apply Complex.ext <;> simp [_root_.Formalism.MainNotions.S.unrealify]
open MeasureTheory Matrix Filter Topology in
open scoped InnerProductSpace ENNReal Nat in
private lemma lieNCond_zero {k r : ℕ} :
    _root_.GlobalTheory.CellDens.LieN.Cond k r (0 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :=
  ⟨by simp, fun _ _ _ => rfl⟩
open MeasureTheory Matrix Filter Topology in
open scoped InnerProductSpace ENNReal Nat in
private lemma unrealify_add_flag_measures {m : ℕ} (x y : EuclideanSpace ℝ (Fin m × Fin m × Bool)) :
    _root_.Formalism.MainNotions.S.unrealify (x + y) = _root_.Formalism.MainNotions.S.unrealify x + _root_.Formalism.MainNotions.S.unrealify y := by
  ext i j
  apply Complex.ext <;> simp [_root_.Formalism.MainNotions.S.unrealify]
open MeasureTheory Matrix Filter Topology in
open scoped InnerProductSpace ENNReal Nat in
private lemma lieNCond_add {k r : ℕ} {X Y : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hX : _root_.GlobalTheory.CellDens.LieN.Cond k r X) (hY : _root_.GlobalTheory.CellDens.LieN.Cond k r Y) :
    _root_.GlobalTheory.CellDens.LieN.Cond k r (X + Y) := by
  refine ⟨?_, fun i j h => ?_⟩
  · rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hX.1, hY.1, add_zero]
  · rw [Matrix.add_apply, hX.2 i j h, hY.2 i j h, add_zero]
open MeasureTheory Matrix Filter Topology in
open scoped InnerProductSpace ENNReal Nat in
private lemma unrealify_smul_flag_measures {m : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin m × Fin m × Bool)) :
    _root_.Formalism.MainNotions.S.unrealify (c • x) = (c : ℂ) • _root_.Formalism.MainNotions.S.unrealify x := by
  ext i j
  apply Complex.ext <;> simp [_root_.Formalism.MainNotions.S.unrealify]
open MeasureTheory Matrix Filter Topology in
open scoped InnerProductSpace ENNReal Nat in
private lemma lieNCond_smul {k r : ℕ} (c : ℝ) (X : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
    (hX : _root_.GlobalTheory.CellDens.LieN.Cond k r X) :
    _root_.GlobalTheory.CellDens.LieN.Cond k r ((c : ℂ) • X) := by
  refine ⟨?_, fun i j h => ?_⟩
  · rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, ← smul_add, hX.1, smul_zero]
  · rw [Matrix.smul_apply, hX.2 i j h, smul_zero]
open MeasureTheory Matrix Filter Topology in
open scoped InnerProductSpace ENNReal Nat in
private lemma mul_apply_eq_zero_of_level_le {n : ℕ} (f : Fin n → ℕ) (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, f j ≤ f i → A i j = 0) (hB : ∀ i j, f j ≤ f i → B i j = 0) :
    ∀ i j, f j ≤ f i → (A * B) i j = 0 := by
  intro i j h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : f l ≤ f i
  · rw [hA i l hl, zero_mul]
  · rw [hB l j (by omega), mul_zero]
open MeasureTheory Matrix Filter Topology in
open scoped InnerProductSpace ENNReal Nat in
private lemma pow_succ_apply_eq_zero_of_level_le {n : ℕ} (f : Fin n → ℕ)
    (Y : Matrix (Fin n) (Fin n) ℂ) (hY : ∀ i j, f j ≤ f i → Y i j = 0) :
    ∀ m i j, f j ≤ f i → (Y ^ (m + 1)) i j = 0 := by
  intro m
  induction m with
  | zero => simpa using hY
  | succ m ih =>
    intro i j h
    rw [pow_succ]
    exact mul_apply_eq_zero_of_level_le f _ _ ih hY i j h
open MeasureTheory Matrix Filter Topology in
open scoped InnerProductSpace ENNReal Nat in
private lemma exp_apply_eq_one_apply_of_level_le {n : ℕ} (f : Fin n → ℕ) (Y : Matrix (Fin n) (Fin n) ℂ)
    (hY : ∀ i j, f j ≤ f i → Y i j = 0) (i j : Fin n) (h : f j ≤ f i) :
    NormedSpace.exp Y i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
  letI : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  have hs : HasSum (fun m : ℕ => ((m.factorial : ℂ)⁻¹ • Y ^ m)) (NormedSpace.exp Y) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) Y
  have hs' : HasSum (fun m : ℕ => ((m.factorial : ℂ)⁻¹ • Y ^ m) i j) (NormedSpace.exp Y i j) :=
    Pi.hasSum.1 (Pi.hasSum.1 hs i) j
  refine hs'.unique ?_
  convert hasSum_single (f := fun m : ℕ => ((m.factorial : ℂ)⁻¹ • Y ^ m) i j) 0 ?_ using 1
  · simp
  · intro m hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    simp [Matrix.smul_apply, pow_succ_apply_eq_zero_of_level_le f Y hY m i j h]
open MeasureTheory Matrix Filter Topology in
open scoped InnerProductSpace ENNReal Nat in
private lemma exp_mem_Nset_of_lieNCond {k r : ℕ}
    (Y : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
    (hY : _root_.GlobalTheory.CellDens.LieN.Cond k r Y) : NormedSpace.exp Y ∈ _root_.Formalism.QuantumDeterminants.Nset k r := by
  rw [_root_.Formalism.QuantumDeterminants.WeylGroupFacts.nset_iff]
  refine ⟨?_, ?_⟩
  · show (NormedSpace.exp Y)ᴴ * _root_.Formalism.QuantumDeterminants.Hpk k r * NormedSpace.exp Y = _root_.Formalism.QuantumDeterminants.Hpk k r
    have hH2 : _root_.Formalism.QuantumDeterminants.Hpk k r * _root_.Formalism.QuantumDeterminants.Hpk k r = 1 := _root_.Formalism.QuantumDeterminants.GBasic.Hpk_sq k r
    have hinv : (_root_.Formalism.QuantumDeterminants.Hpk k r)⁻¹ = _root_.Formalism.QuantumDeterminants.Hpk k r := Matrix.inv_eq_left_inv hH2
    have hunit : IsUnit (_root_.Formalism.QuantumDeterminants.Hpk k r) := ⟨⟨_, _, hH2, hH2⟩, rfl⟩
    have e1 : Yᴴ * _root_.Formalism.QuantumDeterminants.Hpk k r = -(_root_.Formalism.QuantumDeterminants.Hpk k r * Y) := eq_neg_of_add_eq_zero_left hY.1
    have hYh : Yᴴ = _root_.Formalism.QuantumDeterminants.Hpk k r * -Y * (_root_.Formalism.QuantumDeterminants.Hpk k r)⁻¹ := by
      rw [hinv]
      calc Yᴴ = Yᴴ * _root_.Formalism.QuantumDeterminants.Hpk k r * _root_.Formalism.QuantumDeterminants.Hpk k r := by rw [Matrix.mul_assoc, hH2, Matrix.mul_one]
        _ = _root_.Formalism.QuantumDeterminants.Hpk k r * -Y * _root_.Formalism.QuantumDeterminants.Hpk k r := by rw [e1, Matrix.mul_neg]
    have hc : (NormedSpace.exp Y)ᴴ = _root_.Formalism.QuantumDeterminants.Hpk k r * NormedSpace.exp (-Y) * _root_.Formalism.QuantumDeterminants.Hpk k r := by
      rw [← Matrix.exp_conjTranspose, hYh, Matrix.exp_conj _ _ hunit, hinv]
    calc (NormedSpace.exp Y)ᴴ * _root_.Formalism.QuantumDeterminants.Hpk k r * NormedSpace.exp Y
        = _root_.Formalism.QuantumDeterminants.Hpk k r * (NormedSpace.exp (-Y) * NormedSpace.exp Y) := by
          rw [hc]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (_root_.Formalism.QuantumDeterminants.Hpk k r) (_root_.Formalism.QuantumDeterminants.Hpk k r), hH2, Matrix.one_mul]
      _ = _root_.Formalism.QuantumDeterminants.Hpk k r := by
          rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl Y)), neg_add_cancel,
            NormedSpace.exp_zero, Matrix.mul_one]
  · unfold _root_.Formalism.QuantumDeterminants.WeylGroupFacts.col
    intro i j hj hij
    rw [exp_apply_eq_one_apply_of_level_le (_root_.GlobalTheory.CellDens.lev k r) Y hY.2 i j ?_,
      Matrix.one_apply]
    unfold _root_.GlobalTheory.CellDens.lev
    rcases hij with hij | hij <;> split_ifs <;> omega
open MeasureTheory Matrix Filter Topology in
open scoped InnerProductSpace ENNReal Nat in
private lemma equiv_symm_realifyFun_unrealify {m : ℕ} (x : EuclideanSpace ℝ (Fin m × Fin m × Bool)) :
    (WithLp.equiv 2 (Fin m × Fin m × Bool → ℝ)).symm (_root_.Formalism.MainNotions.S.realifyFun (_root_.Formalism.MainNotions.S.unrealify x)) = x := by
  ext p
  obtain ⟨i, j, b⟩ := p
  cases b <;> simp [_root_.Formalism.MainNotions.S.unrealify, _root_.Formalism.MainNotions.S.realifyFun]
end GlobalTheory.CellDens.LieN
end
end

set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.CellDens
open scoped InnerProductSpace ENNReal Nat
noncomputable section
open GlobalTheory GlobalTheory.CellDens GlobalTheory.CellDens.LieN
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace ENNReal Nat
namespace GlobalTheory.CellDens.LieN
namespace _root_.GlobalTheory.CellDens.LieN
theorem _root_.solution : ∀ (k r : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool)),
    (x ∈ _root_.Formalism.MainNotions.S.lieE (_root_.Formalism.QuantumDeterminants.Nset k r) ↔ ((_root_.Formalism.MainNotions.S.unrealify x)ᴴ * _root_.Formalism.QuantumDeterminants.Hpk k r + _root_.Formalism.QuantumDeterminants.Hpk k r * _root_.Formalism.MainNotions.S.unrealify x = 0 ∧
      ∀ i j : Fin (2 * r + k + 1),
        _root_.GlobalTheory.CellDens.lev k r j ≤ _root_.GlobalTheory.CellDens.lev k r i →
          _root_.Formalism.MainNotions.S.unrealify x i j = 0)) ∧
    (x ∈ _root_.Formalism.MainNotions.S.lieE (_root_.Formalism.QuantumDeterminants.Nset k r) → NormedSpace.exp (_root_.Formalism.MainNotions.S.unrealify x) ∈ _root_.Formalism.QuantumDeterminants.Nset k r) := by
  intro k r x
  have key : ∀ y : EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool),
      y ∈ _root_.Formalism.MainNotions.S.lieE (_root_.Formalism.QuantumDeterminants.Nset k r) ↔ _root_.GlobalTheory.CellDens.LieN.Cond k r (_root_.Formalism.MainNotions.S.unrealify y) := by
    intro y
    constructor
    · intro hy
      unfold _root_.Formalism.MainNotions.S.lieE at hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨X, hX, rfl⟩ := hz
        rw [unrealify_eq_of_realifyFun_coords _ X (fun _ => rfl)]
        exact lieNCond_of_exp_smul_mem_Nset X hX
      | zero =>
        rw [unrealify_zero_flag_measures]
        exact lieNCond_zero
      | add z w _ _ hz hw =>
        rw [unrealify_add_flag_measures]
        exact lieNCond_add hz hw
      | smul c z _ hz =>
        rw [unrealify_smul_flag_measures]
        exact lieNCond_smul c _ hz
    · intro hy
      unfold _root_.Formalism.MainNotions.S.lieE
      refine Submodule.subset_span ⟨_root_.Formalism.MainNotions.S.unrealify y, fun t => exp_mem_Nset_of_lieNCond _
        (lieNCond_smul t _ hy), ?_⟩
      exact equiv_symm_realifyFun_unrealify y
  exact ⟨key x, fun hx => exp_mem_Nset_of_lieNCond _ ((key x).1 hx)⟩
end _root_.GlobalTheory.CellDens.LieN
end GlobalTheory.CellDens.LieN
