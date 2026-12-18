-- Prove2me | solution 1 for RobustTechReg.lemma_7
-- status  : ACCEPTED   (disprove)
-- author  : @amenyxia
-- created : 2026-12-18T06:50:08.359624+00:00
-- url     : https://prove2.me/submissions/7abda14b-2228-4f5a-84f0-66023ba647f6

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome

set_option autoImplicit false
set_option warn.classDefReducibility false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open RobustTechReg

section Counterexample

universe u

private def L01 : TechSpace where
  carrier := {0, 1}
  isCompact := (Set.Finite.insert 0 (Set.finite_singleton 1)).isCompact
  nonempty := ⟨0, by simp⟩
  nonneg := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> norm_num
  discrete_or_continuous := Or.inl (Set.Finite.insert 0 (Set.finite_singleton 1))

private lemma L01_lvl_eq (x : L01.Lvl) : (x : ℝ) = 0 ∨ (x : ℝ) = 1 := by
  have hx := x.2
  simp only [L01, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  exact hx

private lemma l0_mem : (0 : ℝ) ∈ L01.carrier := by simp [L01]
private lemma l1_mem : (1 : ℝ) ∈ L01.carrier := by simp [L01]

private def lvl0 : L01.Lvl := ⟨0, l0_mem⟩
private def lvl1 : L01.Lvl := ⟨1, l1_mem⟩

private lemma lvl_cases (x : L01.Lvl) : x = lvl0 ∨ x = lvl1 := by
  rcases L01_lvl_eq x with h | h
  · left; exact Subtype.ext h
  · right; exact Subtype.ext h

private lemma lvl0_lt_lvl1 : lvl0 < lvl1 := by
  change (0 : ℝ) < 1
  norm_num

private lemma lvl_le_lvl1 (x : L01.Lvl) : x ≤ lvl1 := by
  rcases lvl_cases x with rfl | rfl
  · exact le_of_lt lvl0_lt_lvl1
  · exact le_rfl

private def v01 : StatePayoff where
  good := id
  bad := fun l => -2 * l

private lemma hv01 : IsPrincipalPayoff v01 where
  good_strictMono := fun _ _ _ _ h => h
  bad_strictAnti := fun _ _ _ _ h => by dsimp [v01]; linarith
  good_C1 := contDiffOn_id
  bad_C1 := contDiffOn_const.mul contDiffOn_id
  good_zero := rfl
  bad_zero := by dsimp [v01]; ring

private noncomputable def μBool : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure
private noncomputable def μUnif : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
private noncomputable def P_base : Measure (Bool × ℝ) := μBool.prod μUnif

private lemma isProb_μBool : IsProbabilityMeasure μBool :=
  PMF.toMeasure.isProbabilityMeasure _

private lemma isProb_μUnif : IsProbabilityMeasure μUnif := by
  constructor
  rw [μUnif, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  norm_num

private lemma isProb_P_base : IsProbabilityMeasure P_base := by
  have := isProb_μBool
  have := isProb_μUnif
  dsimp [P_base]
  infer_instance

private lemma measurable_ULift_up {α : Type*} [MeasurableSpace α] :
    Measurable (ULift.up : α → ULift.{u} α) :=
  fun _ hs => hs

private lemma measurable_ULift_down {α : Type*} [MeasurableSpace α] :
    Measurable (ULift.down : ULift.{u} α → α) := by
  intro s hs
  change MeasurableSet (ULift.up ⁻¹' (ULift.down ⁻¹' s))
  simpa [Set.preimage_preimage] using hs

private noncomputable def P01 : Measure (ULift.{u} (Bool × ℝ)) := P_base.map ULift.up

private lemma isProb_P01 : IsProbabilityMeasure P01.{u} := by
  have := isProb_P_base
  exact Measure.isProbabilityMeasure_map measurable_ULift_up.aemeasurable

private def θ01 (ω : ULift.{u} (Bool × ℝ)) : ℝ := if ω.down.1 then 1 else 0

private lemma θ01_binary (ω : ULift.{u} (Bool × ℝ)) : θ01 ω = 0 ∨ θ01 ω = 1 := by
  dsimp [θ01]; split_ifs <;> simp

private noncomputable def M01 : Model (ULift.{u} (Bool × ℝ)) where
  P := P01.{u}
  isProb := isProb_P01.{u}
  θ := θ01.{u}
  θ_meas := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_singleton true).preimage (measurable_fst.comp measurable_ULift_down)
  θ_binary := θ01_binary
  v := v01
  hv := hv01

private lemma M01_prior : M01.{u}.prior = 1 / 2 := by
  have := isProb_P_base
  have := isProb_μBool
  have := isProb_μUnif
  dsimp [Model.prior, M01, P01]
  rw [integral_map measurable_ULift_up.aemeasurable]
  · change ∫ x : Bool × ℝ, (fun y : Bool × ℝ => if y.1 then (1 : ℝ) else 0) x ∂(μBool.prod μUnif) = 1 / 2
    rw [integral_prod (fun y : Bool × ℝ => if y.1 then (1 : ℝ) else 0)
      (Integrable.of_bound (Measurable.ite ((measurableSet_singleton true).preimage measurable_fst) measurable_const measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun x => by split_ifs <;> norm_num))]
    have hconst : ∀ x : Bool, ∫ _ : ℝ, (if x then (1 : ℝ) else 0) ∂μUnif = if x then 1 else 0 := by
      intro x
      simp [integral_const, Measure.real, measure_univ]
    simp_rw [hconst]
    rw [integral_fintype]
    simp [μBool, Measure.real, PMF.uniformOfFintype_apply]
    norm_num
  · exact (Measurable.ite ((measurableSet_singleton true).preimage (measurable_fst.comp measurable_ULift_down)) measurable_const measurable_const).aestronglyMeasurable

private def G01 : Filtration L01.Lvl (inferInstance : MeasurableSpace (ULift.{u} (Bool × ℝ))) where
  seq := fun _ => ⊥
  mono' := fun _ _ _ => le_rfl
  le' := fun _ => bot_le

private lemma G01_top : Filtration.top' G01.{u} = ⊥ := by
  dsimp [Filtration.top', G01]
  exact iSup_const

private lemma M01_stateLaw_eq (t : ℝ) (ht : t = 0 ∨ t = 1) :
    IsProbabilityMeasure (M01.{u}.stateLaw t) := by
  have : IsProbabilityMeasure M01.{u}.P := isProb_P01.{u}
  have := isProb_P_base
  have := isProb_μBool
  have := isProb_μUnif
  dsimp [Model.stateLaw]
  have hpos : M01.{u}.P (M01.{u}.θ ⁻¹' {t}) ≠ 0 := by
    have hmeas : MeasurableSet (θ01.{u} ⁻¹' {t}) := (measurableSet_singleton t).preimage M01.{u}.θ_meas
    change P01.{u} (θ01.{u} ⁻¹' {t}) ≠ 0
    rw [P01, Measure.map_apply measurable_ULift_up hmeas]
    have hpre : ULift.up ⁻¹' (θ01.{u} ⁻¹' {t}) = (if t = 1 then ({true} : Set Bool) else {false}) ×ˢ (Set.univ : Set ℝ) := by
      ext ⟨b, x⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, θ01, Set.mem_prod, Set.mem_univ, and_true]
      rcases ht with rfl | rfl <;> cases b <;> simp
    rw [hpre, P_base, Measure.prod_prod]
    simp only [measure_univ, mul_one]
    split_ifs <;> simp [μBool, PMF.uniformOfFintype_apply]
  exact cond_isProbabilityMeasure hpos

private lemma trim_top_eq :
    (M01.{u}.stateLaw 0).trim (Filtration.top'_le G01.{u}) =
    (M01.{u}.stateLaw 1).trim (Filtration.top'_le G01.{u}) := by
  have hp0 := M01_stateLaw_eq.{u} 0 (Or.inl rfl)
  have hp1 := M01_stateLaw_eq.{u} 1 (Or.inr rfl)
  refine @Measure.ext _ (Filtration.top' G01.{u}) _ _ fun s hs => ?_
  have hs' : MeasurableSet[(⊥ : MeasurableSpace _)] s := G01_top ▸ hs
  rw [trim_measurableSet_eq (Filtration.top'_le G01.{u}) hs,
      trim_measurableSet_eq (Filtration.top'_le G01.{u}) hs]
  rcases MeasurableSpace.measurableSet_bot_iff.mp hs' with rfl | rfl
  · simp [measure_empty]
  · simp [measure_univ]

private noncomputable def S01 : Setting M01.{u} L01 where
  G := G01.{u}
  G_rc := by
    intro l
    simp only [G01]
    refine iInf_le_of_le 1 (iInf_le_of_le one_pos ?_)
    exact iSup₂_le fun _ _ => le_rfl
  signal := by
    refine ⟨1, fun _ _ _ => 0, fun _ => measurable_const, fun _ _ => continuousWithinAt_const, fun l => ?_⟩
    dsimp [G01]
    symm
    refine le_antisymm (iSup₂_le fun l' _ => ?_) bot_le
    rw [MeasurableSpace.comap_const]
  absCont := by
    intro _ _
    rw [trim_top_eq.{u}]
    exact ⟨Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩
  adverse := by
    intro _ _ hne
    exact absurd trim_top_eq.{u}.symm hne
  rich := by
    have := isProb_P01.{u}
    have := isProb_P_base
    have := isProb_μBool
    have := isProb_μUnif
    refine ⟨fun ω => ω.down.2, measurable_snd.comp measurable_ULift_down, ?_, ?_⟩
    · change P01.{u}.map (Prod.snd ∘ ULift.down) = μUnif
      rw [P01, Measure.map_map (measurable_snd.comp measurable_ULift_down) measurable_ULift_up]
      have hcomp : (Prod.snd ∘ ULift.down) ∘ (ULift.up : Bool × ℝ → ULift.{u} (Bool × ℝ)) = Prod.snd := rfl
      rw [hcomp, P_base, Measure.map_snd_prod]
      change μBool Set.univ • μUnif = μUnif
      rw [measure_univ, one_smul]
    · rw [G01_top, sup_bot_eq]
      rw [Indep_iff]
      intro s t hs ht
      rcases hs with ⟨A, hA, rfl⟩
      rcases ht with ⟨B, hB, rfl⟩
      change P01.{u} (((fun ω : ULift.{u} (Bool × ℝ) => ω.down.2) ⁻¹' A) ∩ (θ01.{u} ⁻¹' B)) =
        P01.{u} ((fun ω : ULift.{u} (Bool × ℝ) => ω.down.2) ⁻¹' A) * P01.{u} (θ01.{u} ⁻¹' B)
      have hs_m : MeasurableSet ((fun ω : ULift.{u} (Bool × ℝ) => ω.down.2) ⁻¹' A) :=
        hA.preimage (measurable_snd.comp measurable_ULift_down)
      have ht_m : MeasurableSet (θ01.{u} ⁻¹' B) := hB.preimage M01.{u}.θ_meas
      rw [P01, Measure.map_apply measurable_ULift_up (hs_m.inter ht_m),
          Measure.map_apply measurable_ULift_up hs_m,
          Measure.map_apply measurable_ULift_up ht_m]
      have hp1 : ULift.up ⁻¹' (((fun ω : ULift.{u} (Bool × ℝ) => ω.down.2) ⁻¹' A) ∩ (θ01.{u} ⁻¹' B)) =
          ((fun b : Bool => if b then (1 : ℝ) else 0) ⁻¹' B) ×ˢ A := by
        ext ⟨b, x⟩
        simp [θ01, and_comm]
      have hp2 : ULift.up ⁻¹' ((fun ω : ULift.{u} (Bool × ℝ) => ω.down.2) ⁻¹' A) = Set.univ ×ˢ A := by
        ext ⟨b, x⟩; simp
      have hp3 : ULift.up ⁻¹' (θ01.{u} ⁻¹' B) = ((fun b : Bool => if b then (1 : ℝ) else 0) ⁻¹' B) ×ˢ Set.univ := by
        ext ⟨b, x⟩; simp [θ01]
      rw [hp1, hp2, hp3, P_base, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
      simp only [measure_univ, one_mul, mul_comm]

private lemma ui_zero (P : Measure (ULift.{u} (Bool × ℝ))) {ι : Type*} :
    UniformIntegrable (fun (_ : ι) (_ : ULift.{u} (Bool × ℝ)) => (0 : ℝ)) 1 P := by
  refine ⟨fun _ => aestronglyMeasurable_const, ?_, ?_⟩
  · intro ε _
    refine ⟨1, one_pos, fun _ _ _ _ => ?_⟩
    simp
  · refine ⟨0, fun _ => ?_⟩
    simp

private lemma stopSigma_le {L : TechSpace} {Ω : Type*} [m0 : MeasurableSpace Ω]
    (F : Filtration L.Lvl m0) (ℓ : Ω → L.Lvl) : stopSigma F ℓ ≤ m0 := by
  refine MeasurableSpace.generateFrom_le fun s hs => ?_
  exact Filtration.top'_le F s hs.1

private lemma payVal_lvl0 (F : Filtration L01.Lvl (inferInstance : MeasurableSpace (ULift.{u} (Bool × ℝ)))) :
    payVal M01.{u} F M01.{u}.v (fun _ => lvl0) = 0 := by
  dsimp [payVal, StatePayoff.ind, M01, v01, lvl0]
  simp

private lemma payVal_lvl1_ae (F : Filtration L01.Lvl (inferInstance : MeasurableSpace (ULift.{u} (Bool × ℝ))))
    (ℓ : ULift.{u} (Bool × ℝ) → L01.Lvl) (hℓ : ℓ =ᵐ[P01.{u}] fun _ => lvl1) :
    payVal M01.{u} F M01.{u}.v ℓ = -1 / 2 := by
  have : IsProbabilityMeasure P01.{u} := isProb_P01.{u}
  have hle : stopSigma F ℓ ≤ (inferInstance : MeasurableSpace (ULift.{u} (Bool × ℝ))) := stopSigma_le F _
  have : IsFiniteMeasure (P01.{u}.trim hle) := isFiniteMeasure_trim hle
  have hint : Integrable (P01.{u}[θ01.{u} | stopSigma F ℓ]) P01.{u} :=
    integrable_condExp
  have hce : ∫ ω, (P01.{u}[θ01.{u} | stopSigma F ℓ]) ω ∂P01.{u} = ∫ ω, θ01.{u} ω ∂P01.{u} :=
    integral_condExp hle
  have hae : (fun ω => M01.{u}.v.ind (belief M01.{u} F ℓ ω) (ℓ ω)) =ᵐ[P01.{u}]
      (fun ω => 3 * (P01.{u}[θ01.{u} | stopSigma F ℓ]) ω - 2) := by
    filter_upwards [hℓ] with ω hω
    dsimp [StatePayoff.ind, M01, v01, belief]
    rw [hω]
    change P01.{u}[θ01.{u} | stopSigma F ℓ] ω * (1 : ℝ) +
        (1 - P01.{u}[θ01.{u} | stopSigma F ℓ] ω) * (-2 * 1) =
      3 * P01.{u}[θ01.{u} | stopSigma F ℓ] ω - 2
    ring
  dsimp [payVal]
  change ∫ ω, M01.{u}.v.ind (belief M01.{u} F ℓ ω) (ℓ ω) ∂P01.{u} = -1 / 2
  rw [integral_congr_ae hae, integral_sub (hint.const_mul 3) (integrable_const 2),
      integral_const_mul, hce]
  have hp : ∫ ω, θ01.{u} ω ∂P01.{u} = 1 / 2 := M01_prior.{u}
  change 3 * (∫ ω, θ01.{u} ω ∂P01.{u}) - ∫ _ : ULift.{u} (Bool × ℝ), (2 : ℝ) ∂P01.{u} = -1 / 2
  rw [hp]
  simp [integral_const, Measure.real, measure_univ]
  norm_num

private lemma G01_stop_const (ℓ : ULift.{u} (Bool × ℝ) → L01.Lvl) (hℓ : IsStopLevel S01.{u}.G ℓ) :
    (∀ ω, ℓ ω = lvl0) ∨ (∀ ω, ℓ ω = lvl1) := by
  have hm : MeasurableSet[(⊥ : MeasurableSpace _)] {ω | ℓ ω ≤ lvl0} := by
    have hm0 := hℓ lvl0
    have heq : {ω | ((ℓ ω : L01.Lvl) : WithTop L01.Lvl) ≤ lvl0} = {ω | ℓ ω ≤ lvl0} := by
      ext ω; simp [WithTop.coe_le_coe]
    rw [heq] at hm0
    exact hm0
  rcases MeasurableSpace.measurableSet_bot_iff.mp hm with hemp | huniv
  · right
    intro ω
    have hnot : ¬ ℓ ω ≤ lvl0 := by
      intro h
      have : ω ∈ (∅ : Set _) := hemp ▸ h
      exact this
    rcases lvl_cases (ℓ ω) with h0 | h1
    · exact absurd (le_of_eq h0) hnot
    · exact h1
  · left
    intro ω
    have hmem : ω ∈ {ω | ℓ ω ≤ lvl0} := huniv.symm ▸ Set.mem_univ ω
    rcases lvl_cases (ℓ ω) with h0 | h1
    · exact h0
    · exfalso; exact not_le_of_gt lvl0_lt_lvl1 (h1 ▸ hmem)

private lemma isStop_const (F : Filtration L01.Lvl (inferInstance : MeasurableSpace (ULift.{u} (Bool × ℝ))))
    (c : L01.Lvl) : IsStopLevel F (fun _ => c) := by
  intro i
  change MeasurableSet[F i] {ω | ((c : L01.Lvl) : WithTop L01.Lvl) ≤ i}
  by_cases hi : c ≤ i
  · have heq : {ω : ULift.{u} (Bool × ℝ) | ((c : L01.Lvl) : WithTop L01.Lvl) ≤ i} = Set.univ := by
      ext ω; simp [WithTop.coe_le_coe, hi]
    exact heq.symm ▸ @MeasurableSet.univ _ (F i)
  · have heq : {ω : ULift.{u} (Bool × ℝ) | ((c : L01.Lvl) : WithTop L01.Lvl) ≤ i} = ∅ := by
      ext ω; simp [WithTop.coe_le_coe, hi]
    exact heq.symm ▸ @MeasurableSet.empty _ (F i)

private lemma isLBar_01 : IsLBar S01.{u} (fun _ => lvl0) := by
  have hstop0 := isStop_const S01.{u}.G lvl0
  constructor
  · refine ⟨hstop0, fun ℓ' hℓ' => ?_⟩
    rcases G01_stop_const ℓ' hℓ' with h0 | h1
    · have heq : ℓ' = fun _ => lvl0 := funext h0
      rw [heq]
    · have heq : ℓ' = fun _ => lvl1 := funext h1
      rw [heq, payVal_lvl1_ae _ _ (ae_of_all _ fun _ => rfl), payVal_lvl0]
      norm_num
  · intro ℓ' hℓ'
    rcases G01_stop_const ℓ' hℓ'.1 with h0 | h1
    · exact ae_of_all _ fun ω => le_of_eq (h0 ω)
    · exfalso
      have hle := hℓ'.2 (fun _ => lvl0) hstop0
      have heq : ℓ' = fun _ => lvl1 := funext h1
      rw [heq, payVal_lvl1_ae _ _ (ae_of_all _ fun _ => rfl), payVal_lvl0] at hle
      norm_num at hle

private lemma inPhi_top : InPhi S01.{u} (fun _ _ => (⊤ : EReal)) := by
  refine ⟨fun _ => measurable_const, fun _ => lowerSemicontinuous_const, ?_⟩
  have htr : (fun ℓ : {ℓ : ULift.{u} (Bool × ℝ) → L01.Lvl // IsStopLevel S01.{u}.G ℓ} =>
      fun _ : ULift.{u} (Bool × ℝ) => ((⊤ : EReal)).toReal) = fun _ _ => (0 : ℝ) := by
    ext _ _; exact EReal.toReal_top
  rw [htr]
  exact ui_zero P01.{u}

private lemma lwo_top : IsLimitWithOption S01.{u} (fun _ _ => (⊤ : EReal)) (fun _ => lvl0) :=
  ⟨fun _ _ => ae_of_all _ fun _ _ => rfl, fun _ _ _ => ae_of_all _ fun _ => le_rfl⟩

private lemma inPhi_sandbox : InPhi S01.{u} (sandbox (fun _ : ULift.{u} (Bool × ℝ) => lvl0)) := by
  refine ⟨fun _ => measurable_const, fun _ => ?_, ?_⟩
  · rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro y
    by_cases hytop : y = ⊤
    · subst hytop
      have heq : (fun l : L01.Lvl => if l ≤ lvl0 then (0 : EReal) else ⊤) ⁻¹' Set.Ioi ⊤ = ∅ := by
        ext l; simp
      change IsOpen ((fun l : L01.Lvl => if l ≤ lvl0 then (0 : EReal) else ⊤) ⁻¹' Set.Ioi ⊤)
      rw [heq]; exact isOpen_empty
    · by_cases hy0 : y < 0
      · have heq : (fun l : L01.Lvl => if l ≤ lvl0 then (0 : EReal) else ⊤) ⁻¹' Set.Ioi y = Set.univ := by
          ext l
          simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
          split_ifs
          · exact hy0
          · exact lt_of_lt_of_le hy0 le_top
        change IsOpen ((fun l : L01.Lvl => if l ≤ lvl0 then (0 : EReal) else ⊤) ⁻¹' Set.Ioi y)
        rw [heq]; exact isOpen_univ
      · have h0y : (0 : EReal) ≤ y := not_lt.mp hy0
        have hlt_top : y < ⊤ := lt_top_iff_ne_top.mpr hytop
        have heq : (fun l : L01.Lvl => if l ≤ lvl0 then (0 : EReal) else ⊤) ⁻¹' Set.Ioi y =
            {l : L01.Lvl | (0 : ℝ) < l} := by
          ext l
          simp only [Set.mem_preimage, Set.mem_Ioi]
          rcases lvl_cases l with rfl | rfl
          · simp only [le_refl, ↓reduceIte, lvl0]
            exact ⟨fun h => absurd h (not_lt.mpr h0y), fun h => by norm_num at h⟩
          · have hnot : ¬ lvl1 ≤ lvl0 := not_le_of_gt lvl0_lt_lvl1
            have hval : (if lvl1 ≤ lvl0 then (0 : EReal) else ⊤) = ⊤ := if_neg hnot
            change y < (if lvl1 ≤ lvl0 then (0 : EReal) else ⊤) ↔ (0 : ℝ) < (lvl1 : ℝ)
            rw [hval]
            exact ⟨fun _ => by change (0 : ℝ) < 1; norm_num, fun _ => hlt_top⟩
        change IsOpen ((fun l : L01.Lvl => if l ≤ lvl0 then (0 : EReal) else ⊤) ⁻¹' Set.Ioi y)
        rw [heq]
        exact isOpen_lt continuous_const continuous_subtype_val
  · have htr : (fun ℓ : {ℓ : ULift.{u} (Bool × ℝ) → L01.Lvl // IsStopLevel S01.{u}.G ℓ} =>
        fun ω => (sandbox (fun _ => lvl0) (ℓ.1 ω) ω).toReal) = fun _ _ => 0 := by
      ext ℓ ω
      dsimp [sandbox]
      split_ifs <;> simp
    rw [htr]
    exact ui_zero P01.{u}

private lemma eExp_bot (P : Measure (ULift.{u} (Bool × ℝ))) [IsProbabilityMeasure P] :
    eExp P (fun _ => ⊥) = ⊥ := by
  dsimp [eExp]
  simp [measure_univ]

private lemma worstD_top_le :
    worstD S01.{u} (fun _ _ => (⊤ : EReal)) ≤ ((-1 / 2 : ℝ) : EReal) := by
  have : IsProbabilityMeasure M01.{u}.P := isProb_P01.{u}
  let FG : Learning S01.{u} := ⟨S01.{u}.G, S01.{u}.G_rc, fun _ => le_rfl⟩
  have hv : M01.{u}.v ∈ AgentPrefs M01.{u}.v :=
    ⟨id, strictMono_id, convexOn_id convex_univ, rfl⟩
  have hle : worstD S01.{u} (fun _ _ => (⊤ : EReal)) ≤
      ((outcome S01.{u} FG M01.{u}.v (fun _ _ => (⊤ : EReal)) : ℝ) : EReal) :=
    (iInf_le _ FG).trans ((iInf_le _ M01.{u}.v).trans (iInf_le _ hv))
  refine hle.trans ?_
  have hobj : ∀ ℓ, agentObj S01.{u} FG M01.{u}.v (fun _ _ => (⊤ : EReal)) ℓ = ⊥ := by
    intro ℓ
    dsimp [agentObj]
    have hfun : (fun ω => ((M01.{u}.v.ind (belief M01.{u} FG.F ℓ ω) (ℓ ω) : ℝ) : EReal) - ⊤) =
        fun _ => ⊥ := by
      ext ω; simp [sub_eq_add_neg]
    rw [hfun]
    exact eExp_bot M01.{u}.P
  have hlstar1 : IsLStar S01.{u} FG M01.{u}.v (fun _ _ => (⊤ : EReal)) (fun _ => lvl1) := by
    refine ⟨⟨isStop_const FG.F lvl1, fun ℓ' _ => by rw [hobj, hobj]⟩, fun ℓ' _ => ?_⟩
    exact ae_of_all _ fun ω => lvl_le_lvl1 (ℓ' ω)
  have hex : ∃ ℓ, IsLStar S01.{u} FG M01.{u}.v (fun _ _ => (⊤ : EReal)) ℓ := ⟨_, hlstar1⟩
  have hout : outcome S01.{u} FG M01.{u}.v (fun _ _ => (⊤ : EReal)) =
      payVal M01.{u} FG.F M01.{u}.v (lstar S01.{u} FG M01.{u}.v (fun _ _ => (⊤ : EReal))) :=
    dif_pos hex
  rw [hout]
  have hae : lstar S01.{u} FG M01.{u}.v (fun _ _ => (⊤ : EReal)) =ᵐ[M01.{u}.P] fun _ => lvl1 := by
    have hspec : IsLStar S01.{u} FG M01.{u}.v (fun _ _ => (⊤ : EReal))
        (lstar S01.{u} FG M01.{u}.v (fun _ _ => (⊤ : EReal))) := by
      dsimp [lstar]; rw [dif_pos hex]; exact hex.choose_spec
    filter_upwards [hlstar1.2 _ hspec.1, hspec.2 _ hlstar1.1] with ω hle1 hle2
    exact le_antisymm hle1 hle2
  rw [payVal_lvl1_ae FG.F _ hae]

private lemma eExp_const (P : Measure (ULift.{u} (Bool × ℝ))) [IsProbabilityMeasure P] (c : ℝ) :
    eExp P (fun _ => (c : EReal)) = (c : EReal) := by
  dsimp [eExp]
  have h1 : ∫⁻ _ : ULift.{u} (Bool × ℝ), (-(c : EReal)).toENNReal ∂P = ENNReal.ofReal (-c) := by
    simp [measure_univ]
  have h2 : ∫⁻ _ : ULift.{u} (Bool × ℝ), ENNReal.ofReal c ∂P = ENNReal.ofReal c := by
    simp [measure_univ]
  rw [h1, h2, if_neg ENNReal.ofReal_ne_top, EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
      ← EReal.coe_sub]
  congr 1
  rcases le_total c 0 with hc | hc
  · rw [max_eq_right hc, max_eq_left (neg_nonneg.mpr hc)]; ring
  · rw [max_eq_left hc, max_eq_right (neg_nonpos.mpr hc)]; ring

private lemma worstD_sandbox_ge :
    (0 : EReal) ≤ worstD S01.{u} (sandbox (fun _ : ULift.{u} (Bool × ℝ) => lvl0)) := by
  have : IsProbabilityMeasure M01.{u}.P := isProb_P01.{u}
  refine le_iInf fun F => le_iInf fun u => le_iInf fun hu => ?_
  by_cases hex : ∃ ℓ, IsLStar S01.{u} F u (sandbox (fun _ => lvl0)) ℓ
  · have hout : outcome S01.{u} F u (sandbox (fun _ => lvl0)) =
        payVal M01.{u} F.F M01.{u}.v (lstar S01.{u} F u (sandbox (fun _ => lvl0))) :=
      dif_pos hex
    rw [hout]
    rcases hu with ⟨g, _, _, rfl⟩
    let ℓs := lstar S01.{u} F (M01.{u}.v.comp g) (sandbox (fun _ => lvl0))
    have hspec : IsLStar S01.{u} F (M01.{u}.v.comp g) (sandbox (fun _ => lvl0)) ℓs := by
      dsimp [ℓs, lstar]; rw [dif_pos hex]; exact hex.choose_spec
    have hopt0 := hspec.1.2 (fun _ => lvl0) (isStop_const F.F lvl0)
    have hval0 : agentObj S01.{u} F (M01.{u}.v.comp g) (sandbox (fun _ => lvl0)) (fun _ => lvl0) =
        ((g 0 : ℝ) : EReal) := by
      dsimp [agentObj]
      have hfun : (fun ω : ULift.{u} (Bool × ℝ) =>
          (((M01.{u}.v.comp g).ind (belief M01.{u} F.F (fun _ => lvl0) ω) lvl0 : ℝ) : EReal) -
          sandbox (fun _ => lvl0) lvl0 ω) =
          fun _ => ((g 0 : ℝ) : EReal) := by
        ext ω
        dsimp [StatePayoff.ind, StatePayoff.comp, M01, v01, lvl0, sandbox]
        simp only [mul_zero, le_refl, ↓reduceIte, sub_zero]
        norm_cast
        ring
      change eExp M01.{u}.P (fun ω : ULift.{u} (Bool × ℝ) =>
          (((M01.{u}.v.comp g).ind (belief M01.{u} F.F (fun _ => lvl0) ω) lvl0 : ℝ) : EReal) -
          sandbox (fun _ => lvl0) lvl0 ω) = ((g 0 : ℝ) : EReal)
      rw [hfun]
      exact eExp_const M01.{u}.P (g 0)
    rw [hval0] at hopt0
    have hnull : M01.{u}.P {ω | ℓs ω = lvl1} = 0 := by
      by_contra hne
      have hbot : agentObj S01.{u} F (M01.{u}.v.comp g) (sandbox (fun _ => lvl0)) ℓs = ⊥ := by
        dsimp [agentObj, eExp]
        have hneg : ∫⁻ ω, (-( ((M01.{u}.v.comp g).ind (belief M01.{u} F.F ℓs ω) (ℓs ω) : ℝ) -
            sandbox (fun _ => lvl0) (ℓs ω) ω )).toENNReal ∂M01.{u}.P = ⊤ := by
          have hge : Set.EqOn (fun _ => (⊤ : ℝ≥0∞))
              (fun ω => (-( ((M01.{u}.v.comp g).ind (belief M01.{u} F.F ℓs ω) (ℓs ω) : ℝ) -
                sandbox (fun _ => lvl0) (ℓs ω) ω )).toENNReal) {ω | ℓs ω = lvl1} := by
            intro ω hω
            dsimp at hω ⊢
            rw [hω]
            have hnot : ¬ lvl1 ≤ lvl0 := not_le_of_gt lvl0_lt_lvl1
            simp [sandbox, hnot, sub_eq_add_neg]
          have hmeas1 : MeasurableSet {ω | ℓs ω = lvl1} := by
            have hcm : {ω | ℓs ω = lvl1} = {ω | ℓs ω ≤ lvl0}ᶜ := by
              ext ω; rcases lvl_cases (ℓs ω) with h | h <;> simp [h, lvl0_lt_lvl1, not_le_of_gt, lvl0_lt_lvl1.ne]
            rw [hcm]
            refine MeasurableSet.compl (F.F.le lvl0 _ ?_)
            have hstop0 := hspec.1.1 lvl0
            have heq : {ω | ((ℓs ω : L01.Lvl) : WithTop L01.Lvl) ≤ lvl0} = {ω | ℓs ω ≤ lvl0} := by
              ext ω; simp [WithTop.coe_le_coe]
            rw [heq] at hstop0
            exact hstop0
          have hle_lint : (⊤ : ℝ≥0∞) * M01.{u}.P {ω | ℓs ω = lvl1} ≤
              ∫⁻ ω, (-( ((M01.{u}.v.comp g).ind (belief M01.{u} F.F ℓs ω) (ℓs ω) : ℝ) -
                sandbox (fun _ => lvl0) (ℓs ω) ω )).toENNReal ∂M01.{u}.P := by
            calc (⊤ : ℝ≥0∞) * M01.{u}.P {ω | ℓs ω = lvl1}
                = ∫⁻ _ in {ω | ℓs ω = lvl1}, (⊤ : ℝ≥0∞) ∂M01.{u}.P := by rw [setLIntegral_const]
              _ = ∫⁻ ω in {ω | ℓs ω = lvl1}, (-( ((M01.{u}.v.comp g).ind (belief M01.{u} F.F ℓs ω) (ℓs ω) : ℝ) -
                    sandbox (fun _ => lvl0) (ℓs ω) ω )).toENNReal ∂M01.{u}.P :=
                  setLIntegral_congr_fun hmeas1 hge
              _ ≤ ∫⁻ ω, (-( ((M01.{u}.v.comp g).ind (belief M01.{u} F.F ℓs ω) (ℓs ω) : ℝ) -
                    sandbox (fun _ => lvl0) (ℓs ω) ω )).toENNReal ∂M01.{u}.P :=
                  setLIntegral_le_lintegral _ _
          rw [ENNReal.top_mul hne] at hle_lint
          exact top_le_iff.mp hle_lint
        rw [if_pos hneg]
      rw [hbot] at hopt0
      exact not_le_of_gt (EReal.bot_lt_coe (g 0)) hopt0
    have hae0 : ∀ᵐ ω ∂M01.{u}.P, ℓs ω = lvl0 := by
      have h0 : M01.{u}.P {ω | ℓs ω ≠ lvl0} = 0 := by
        have heq : {ω | ℓs ω ≠ lvl0} = {ω | ℓs ω = lvl1} := by
          ext ω; rcases lvl_cases (ℓs ω) with h | h <;> simp [h, lvl0_lt_lvl1.ne, lvl0_lt_lvl1.ne']
        rw [heq]; exact hnull
      exact ae_iff.mpr h0
    have hpay : payVal M01.{u} F.F M01.{u}.v ℓs = 0 := by
      dsimp [payVal]
      have haez : (fun ω => M01.{u}.v.ind (belief M01.{u} F.F ℓs ω) (ℓs ω)) =ᵐ[M01.{u}.P] fun _ => 0 := by
        filter_upwards [hae0] with ω hω
        rw [hω]
        dsimp [StatePayoff.ind, M01, v01, lvl0]
        ring
      rw [integral_congr_ae haez, integral_zero]
    rw [hpay]
    exact le_rfl
  · have hout : outcome S01.{u} F u (sandbox (fun _ => lvl0)) = 0 := dif_neg hex
    rw [hout]
    exact le_rfl

end Counterexample

theorem solution : ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (φ : L.Lvl → Ω → EReal) (hφ : InPhi S φ) (hlwo : IsLimitWithOption S φ ℓbar),
    SolvesD S φ) := by
  intro h
  have hsol := @h (ULift.{0} (Bool × ℝ)) inferInstance M01.{0} L01 S01.{0} (fun _ => lvl0) isLBar_01.{0}
    (fun _ _ => ⊤) inPhi_top.{0} lwo_top.{0}
  have hle := hsol.2 (sandbox (fun _ => lvl0)) inPhi_sandbox.{0}
  have hlt : worstD S01.{0} (fun _ _ => (⊤ : EReal)) < worstD S01.{0} (sandbox (fun _ => lvl0)) :=
    lt_of_le_of_lt worstD_top_le.{0} (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num)) worstD_sandbox_ge.{0})
  exact not_le_of_gt hlt hle
