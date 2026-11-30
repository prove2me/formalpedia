-- Prove2me | solution 1 for GlobalTheory.Mean4O.Deg.one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:27:34.008801+00:00
-- url     : https://prove2.me/submissions/cec1fc91-ca7d-4979-af8c-27f49b5da414

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Theorems.hex_5a.hex_f1.Thm_GlobalTheory_Mean4O_Deg_leviAt_add
import Theorems.hex_5d.hex_43.Thm_GlobalTheory_Mean4O_Deg_leviAt_rsmul
import Theorems.hex_62.hex_15.Thm_GlobalTheory_Mean4O_Deg_leviAt_const
import Theorems.hex_40.hex_b0.Thm_GlobalTheory_Mean4O_Deg_smooth_const
import Theorems.hex_30.hex_fc.Thm_GlobalTheory_Mean4O_Deg_mInt_update
import Theorems.hex_c3.hex_24.Thm_GlobalTheory_Mean4O_Deg_eff_nonneg
import Theorems.hex_45.hex_0b.Thm_GlobalTheory_Mean4O_Deg_exists_form
import Theorems.hex_2f.hex_4e.Thm_GlobalTheory_Mean4O_Deg_mInt_rep
import Theorems.hex_75.hex_2e.Thm_GlobalTheory_Mean4O_Deg_tele
import Theorems.hex_cd.hex_ab.Thm_GlobalTheory_Mean4O_Deg_cont_line
import Theorems.hex_17.hex_ce.Thm_GlobalTheory_Mean4O_Deg_nonneg_of_line
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_4d.hex_24.Thm_ReciprocityTheory_AnForm_M_isPshAdd
import Theorems.hex_67.hex_b3.Thm_ReciprocityTheory_AnForm_M_isPshRsmul
import Theorems.hex_22.hex_e1.Thm_ReciprocityTheory_AnForm_M_mIntNonneg
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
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
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.Deg
namespace GlobalTheory.Mean4O.Deg
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X)
    {W : Type} [AddCommGroup W] [Module ℝ W] (th : W → LocPot X) (a Om : LocPot X) (hth : ∀ u, IsPotential A (th u))
    (ha : IsPotential A a) (hOm : IsPotential A Om) (hadd : ∀ v w, LeviEq A (th (v + w)) (th v + th w))
    (hsmul : ∀ (t : ℝ) v, LeviEq A (th (t • v)) ((th v).rsmul t)) (Dm : W → Prop)
    (hnef : ∀ u, Dm u → ∀ ε : ℝ, 0 < ε → ∃ g, A.Smooth g ∧ IsPsh A (th u + Om.rsmul ε + LocPot.ofFun g))
    (hap : IsPsh A a) (d : W) (k : ℝ) (g : X → ℝ) (L : LocPot X) (sc : X → X → ℂ) (n : ℕ) (m : Fin n → ℕ)
    (Z : Fin n → Set X) (hk : 0 < k) (hg : A.Smooth g) (hL : IsPotential A L) (hs : IsSection A L sc)
    (hZ : IsSNC A L sc m Z) (hl : LeviEq A L ((th d + a.rsmul (-1)).rsmul k + LocPot.ofFun g)) (u : W) :
    (∀ s : ℝ, 0 ≤ s → Dm u → Dm (u - s • d) →
      0 ≤ mInt A (fun _ => th (u - s • d) + a.rsmul s + LocPot.ofFun fun _ => 0) (fun _ => 1) ∧
      mInt A (fun _ => th (u - s • d) + a.rsmul s + LocPot.ofFun fun _ => 0) (fun _ => 1) ≤
        mInt A (fun _ => th u) fun _ => 1) ∧
    Tendsto (fun s : ℝ => mInt A (fun _ => th (u - s • d) + a.rsmul s + LocPot.ofFun fun _ => 0) fun _ => 1) (𝓝 0)
      (𝓝 (mInt A (fun _ => th u) fun _ => 1)) := by
  have pA := fun P Q => isPotentialAdd A P Q
  have pS := fun t P => isPotentialRsmul A t P
  have pF := isPotential_ofFun A
  set c : W × ℝ × ℝ → LocPot X := fun v => th v.1 + a.rsmul v.2.1 + Om.rsmul v.2.2 with hcdef
  have hc : ∀ v, IsPotential A (c v) := fun v => pA _ _ (pA _ _ (hth _) (pS _ _ ha)) (pS _ _ hOm)
  have lc : ∀ v j, ∀ y ∈ (A.chart j).target, ∀ w, leviAt A (c v) j y w =
      leviAt A (th v.1) j y w + v.2.1 * leviAt A a j y w + v.2.2 * leviAt A Om j y w := by
    intro v j y hy w
    simp only [hcdef]
    rw [leviAt_add A (pA _ _ (hth _) (pS _ _ ha)) (pS _ _ hOm) j hy, leviAt_add A (hth _) (pS _ _ ha) j hy,
      leviAt_rsmul, leviAt_rsmul]
  obtain ⟨I, hI⟩ := exists_form A c hc
    (fun v w j y hy z => by
      rw [leviAt_add A (hc _) (hc _) j hy, lc _ j y hy, lc _ j y hy, lc _ j y hy, Prod.fst_add, hadd _ _ j y hy,
        leviAt_add A (hth _) (hth _) j hy]
      simp only [Prod.fst_add, Prod.snd_add]
      ring)
    (fun t v j y hy z => by
      rw [leviAt_rsmul, lc _ j y hy, lc _ j y hy, Prod.smul_fst, hsmul _ _ j y hy, leviAt_rsmul]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring)
  have hrep : ∀ (x : Fin e → W × ℝ × ℝ) (P : Fin e → LocPot X), (∀ i, Rep A (c (x i)) (P i)) →
      I x = mInt A P fun _ => 1 := fun x P h => by rw [hI, mInt_rep A (fun i => hc _) h]
  let o : W × ℝ × ℝ := (0, 0, 1)
  let N : Set (W × ℝ × ℝ) := {v | ∀ ε : ℝ, 0 < ε → ∃ P, Rep A (c (v + ε • o)) P ∧ IsPsh A P}
  have hN : ∀ (v : W) (s : ℝ), 0 ≤ s → Dm v → (v, s, 0) ∈ N := by
    intro v s hs0 hv ε hε
    obtain ⟨f, hf, hp⟩ := hnef v hv ε hε
    have p1 := pA _ _ (pA _ _ (hth v) (pS ε _ hOm)) (pF _ hf)
    refine ⟨_, ⟨pA _ _ p1 (pS s _ ha), f, hf, fun j y hy z => ?_⟩,
      isPshAdd A _ _ p1 (pS s _ ha) hp (isPshRsmul A s _ hs0 ha hap)⟩
    rw [leviAt_add A p1 (pS s _ ha) j hy, leviAt_add A (pA _ _ (hth v) (pS ε _ hOm)) (pF _ hf) j hy,
      leviAt_add A (hth v) (pS ε _ hOm) j hy, leviAt_add A (hc _) (pF _ hf) j hy, lc _ j y hy, leviAt_rsmul, leviAt_rsmul]
    simp only [o, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, smul_eq_mul, mul_one, zero_add, mul_zero]
    ring
  have hpos : ∀ x : Fin e → W × ℝ × ℝ, (∀ i, x i ∈ N) → 0 ≤ I x := by
    intro x hx
    refine nonneg_of_line I x (fun _ => o) fun t ht => ?_
    choose P hP hp using fun i => hx i t ht
    rw [hrep _ P hP]
    exact mIntNonneg A P (fun i => (hP i).1) hp _ fun _ => zero_le_one
  let b : W × ℝ × ℝ := (d, -1, 0)
  have hb : Rep A (c (k • b)) L := by
    refine ⟨hL, g, hg, fun j y hy z => ?_⟩
    rw [hl j y hy, leviAt_add A (pS _ _ (pA _ _ (hth _) (pS _ _ ha))) (pF _ hg) j hy, leviAt_rsmul,
      leviAt_add A (hth _) (pS _ _ ha) j hy, leviAt_rsmul, leviAt_add A (hc _) (pF _ hg) j hy, lc _ j y hy]
    simp only [b, Prod.smul_mk, smul_eq_mul, mul_zero]
    rw [hsmul _ _ j y hy, leviAt_rsmul]
    ring
  have heff : ∀ (x : Fin e → W × ℝ × ℝ) i, (∀ l, x l ∈ N) → 0 ≤ I (Function.update x i b) := by
    intro x i hx
    have h1 : 0 ≤ I (Function.update x i (k • b)) := by
      refine nonneg_of_line I _ (Function.update (fun _ => o) i 0) fun t ht => ?_
      choose P hP hp using fun i => hx i t ht
      rw [hrep _ (Function.update P i L) fun l => ?_]
      · cases e with
        | zero => exact i.elim0
        | succ e =>
          rw [mInt_update]
          exact eff_nonneg A L sc m Z hL hs hZ _ (fun _ => (hP _).1) fun _ => hp _
      · by_cases h : l = i
        · subst h; simpa using hb
        · simpa [Function.update_of_ne h] using hP l
    rw [I.map_update_smul, smul_eq_mul] at h1
    exact nonneg_of_mul_nonneg_right (by linarith [mul_comm k (I (Function.update x i b))]) hk
  have e1 : ∀ s : ℝ, mInt A (fun _ => th (u - s • d) + a.rsmul s + LocPot.ofFun fun _ => 0) (fun _ => 1) =
      I fun _ => (u - s • d, s, 0) := by
    intro s
    have p1 := pA _ _ (hth (u - s • d)) (pS s _ ha)
    have p0 := pF _ (smooth_const A 0)
    refine (hrep _ _ fun _ => ⟨pA _ _ p1 p0, _, smooth_const A 0, fun j y hy z => ?_⟩).symm
    rw [leviAt_add A p1 p0 j hy, leviAt_add A (hc _) p0 j hy, lc _ j y hy, leviAt_add A (hth _) (pS s _ ha) j hy,
      leviAt_rsmul]
    ring
  have e2 : mInt A (fun _ => th u) (fun _ => 1) = I fun _ => (u, 0, 0) := by
    refine (hrep _ _ fun _ => ⟨hth u, _, smooth_const A 0, fun j y hy z => ?_⟩).symm
    rw [leviAt_add A (hc _) (pF _ (smooth_const A 0)) j hy, lc _ j y hy, leviAt_const]
    ring
  simp only [e1, e2]
  refine ⟨fun s hs0 hu hu' => ⟨hpos _ fun _ => hN _ _ hs0 hu', ?_⟩, ?_⟩
  · have e3 : ((u - s • d, s, 0) : W × ℝ × ℝ) + s • b = (u, 0, 0) := by simp [b]
    have := tele I N b (u - s • d, s, 0) s hs0 (hN _ _ hs0 hu') (by rw [e3]; exact hN _ _ le_rfl hu) heff
    rwa [e3] at this
  · have := (cont_line I (fun _ => (u, 0, 0)) fun _ => -b).tendsto 0
    simpa [b, sub_eq_add_neg] using this
end GlobalTheory.Mean4O.Deg
