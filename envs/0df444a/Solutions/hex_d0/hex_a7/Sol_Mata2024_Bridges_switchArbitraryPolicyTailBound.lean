-- Prove2me | solution 1 for Mata2024.Bridges.switchArbitraryPolicyTailBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:57:14.692847+00:00
-- url     : https://prove2.me/submissions/b7503bd8-21ae-4bdd-929c-6292c966291e

import Theorems.hex_00.hex_d7.Thm_Mata2024_Bridges_switchCadlag
import Theorems.hex_95.hex_41.Thm_Mata2024_Bridges_switchSuffixObservation
import Theorems.hex_af.hex_7f.Thm_Mata2024_Bridges_switchRestartFullProductLaw
import Theorems.hex_df.hex_44.Thm_Mata2024_Bridges_switchFirstHoldMappedLaw
import Theorems.hex_f3.hex_4d.Thm_Mata2024_Bridges_switchArbitraryRawTailRepresentation
import Theorems.hex_91.hex_74.Thm_Mata2024_Bridges_conditionedSwitchPolicyGeometry
import Theorems.hex_7e.hex_f2.Thm_Mata2024_Bridges_conditionedSwitchTailAdmissible
import Theorems.hex_a8.hex_d0.Thm_Mata2024_Bridges_rawDyadicRegulatorRegularization
import Theorems.hex_4a.hex_5f.Thm_Mata2024_Bridges_stieltjesTailPolicyMeasure
import Theorems.hex_5d.hex_e8.Thm_Mata2024_Bridges_rawSwitchTailCashRepresentation
import Theorems.hex_02.hex_70.Thm_Mata2024_Bridges_lintegralMappedSections
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (i j : E) (hij : i ≠ j) (x : ℝ) (hx : 0 ≤ x)
    (π : Policy Ω) (hπ : switchAdmissible S i x π)
    (L R : ℝ≥0×(ℝ≥0→ℝ)→ℝ) (hmL : Measurable L) (hmR : Measurable R)
    (hFirst : ∀ᵐ ω ∂S.Pmap i, ∀ t < S.hold 0 ω,
      π.L t ω = L (t,S.driver (0,i) ω) ∧ π.R t ω = R (t,S.driver (0,i) ω)) :
    let C := ℝ≥0×(ℝ≥0→ℝ)×ℝ
    let B : Set Ω := {ω | S.state 1 ω = j}
    let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
    let Dlaw := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
    let μ := (ENNReal.ofReal (S.rate i j / exitRate S i) • Tlaw).prod (Dlaw.prod (S.jumpLaw i j))
    let w (a : C) := ENNReal.ofReal (Real.exp (-S.q i*(a.1:ℝ)))
    let H (ω : Ω) : C := (S.hold 0 ω,S.driver (0,i) ω,S.mark (0,i,j) ω)
    ∃ (y : C→ℝ) (a b : C→ℝ≥0∞), Measurable y ∧ Measurable a ∧ Measurable b ∧
      (∀ᵐ ω ∂S.Pmap i, ω ∈ B →
        y (H ω) = x+S.driver (0,i) ω (S.hold 0 ω)+S.mark (0,i,j) ω -
          leftLim (fun s : ℝ => π.L s.toNNReal ω) (S.hold 0 ω:ℝ) +
          leftLim (fun s : ℝ => π.R s.toNNReal ω) (S.hold 0 ω:ℝ)) ∧
      (∀ᵐ h ∂μ, a h < ⊤ ∧ b h < ⊤ ∧
        (a h).toReal - β*(b h).toReal ≤ affineExtend β (V S β) (y h) j) ∧
      (∀ A : ℝ≥0→Ω→ℝ, (∀ t ω,A t ω = π.L t ω) →
        (∫⁻ ω in B,(∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω) ∂pathMeasure (fun u => A u ω)) ∂S.Pmap i)
        = (∫⁻ ω in B,(∫⁻ t in Ico (0:ℝ) (S.hold 0 ω:ℝ),
          ENNReal.ofReal (Real.exp (-S.q i*t)) ∂pathMeasure (fun u => A u ω)) ∂S.Pmap i) + (∫⁻ h,w h*a h ∂μ)) ∧
      (∫⁻ ω in B,(∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω) ∂pathMeasure (fun u => π.R u ω)) ∂S.Pmap i)
        = (∫⁻ ω in B,(∫⁻ t in Ico (0:ℝ) (S.hold 0 ω:ℝ),
          ENNReal.ofReal (Real.exp (-S.q i*t)) ∂pathMeasure (fun u => π.R u ω)) ∂S.Pmap i) + (∫⁻ h,w h*b h ∂μ) := by
  dsimp only
  let C := ℝ≥0×(ℝ≥0→ℝ)×ℝ
  let T : Set Ω := {ω | S.state 1 ω = j}
  let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
  let Dlaw := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
  let μ := (ENNReal.ofReal (S.rate i j / exitRate S i) • Tlaw).prod (Dlaw.prod (S.jumpLaw i j))
  let w (a : C) := ENNReal.ofReal (Real.exp (-S.q i*(a.1:ℝ)))
  let H (ω : Ω) : C := (S.hold 0 ω,S.driver (0,i) ω,S.mark (0,i,j) ω)
  let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
  let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
  let Ξ (n : ℕ) (ω : Ω) : U :=
    (fun k => (S.state (n+k+1) ω,S.hold (n+k) ω),
      fun a => S.driver (a.1+n,a.2) ω,fun a => S.mark (a.val.1+n,a.val.2.1,a.val.2.2) ω)
  let Y (ω : Ω) := (H ω,Ξ 1 ω)
  letI : IsProbabilityMeasure (S.Pmap i) := (hS.1.2.2.1 i).2.1
  letI : IsProbabilityMeasure (S.Pmap j) := (hS.1.2.2.1 j).2.1
  have H₀ := hS.1
  obtain ⟨_,hE,_,hZ,hD,hMark,hPath,_,hCad,_,_,_,_⟩ := H₀
  have hmΞ (n : ℕ) : Measurable (Ξ n) :=
    (measurable_pi_lambda _ (fun k => ((hZ (n+k+1)).1).prodMk (hZ (n+k)).2)).prodMk
      ((measurable_pi_lambda _ (fun a : ℕ×E => hD (a.1+n) a.2)).prodMk
        (measurable_pi_lambda _ (fun a : A => hMark (a.val.1+n) a.val.2.1 a.val.2.2)))
  have hmY : Measurable Y := ((((hZ 0).2).prodMk ((hD 0 i).prodMk (hMark 0 i j)))).prodMk (hmΞ 1)
  have hmT : MeasurableSet T := (hE {j}).preimage (hZ 1).1
  have hLaw := Mata2024.Bridges.switchRestartFullProductLaw S hS.1 i j hij
  change ((S.Pmap i).restrict T).map Y =
    ((((S.Pmap i).restrict T).map (S.hold 0)).prod (Dlaw.prod (S.jumpLaw i j))).prod ((S.Pmap j).map (Ξ 0)) at hLaw
  rw [Mata2024.Bridges.switchFirstHoldMappedLaw S hS.1 i j hij] at hLaw
  have hLaw' : ((S.Pmap i).restrict T).map Y = μ.prod ((S.Pmap j).map (Ξ 0)) := hLaw
  obtain ⟨O,hmO,hVis,hShift⟩ := Mata2024.Bridges.switchSuffixObservation S hS.1 i j
  obtain ⟨L0,R0,y,hL0,hR0,hmy,hAdapt,hTail⟩ :=
    Mata2024.Bridges.switchArbitraryRawTailRepresentation S hS.1 i j x π hπ O hmO (Ξ 0) (Ξ 1) hVis hShift
      L R hmL hmR hFirst
  let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
  let N (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
  let F (z : ℝ≥0×(C×U)) := limUnder atTop (fun n => L0 (d n (N n z.1),z.2))
  let G (z : ℝ≥0×(C×U)) := limUnder atTop (fun n => R0 (d n (N n z.1),z.2))
  let ρ (c : C) : Policy Ω := ⟨fun t ω => F (t,c,Ξ 0 ω),fun t ω => G (t,c,Ξ 0 ω)⟩
  let OX (t : ℝ≥0) (a : C×U) := (O (t,a.2)).1
  have hmOX (t : ℝ≥0) : Measurable (OX t) :=
    measurable_fst.comp (hmO.comp (measurable_const.prodMk measurable_snd))
  have hRaw := Mata2024.Bridges.conditionedSwitchPolicyGeometry S hS.1 i j μ Y hmY (Ξ 0) (hmΞ 0) hLaw'
    (fun t z => L0 (t,z)) (fun t z => R0 (t,z)) OX y
    (fun t => hL0.comp (measurable_const.prodMk measurable_id))
    (fun t => hR0.comp (measurable_const.prodMk measurable_id)) hmOX hmy
    (fun c => (hAdapt c).1) (fun c => (hAdapt c).2)
    (hVis.mono (fun _ hw _ t => congrArg Prod.fst (hw t)))
    ((Mata2024.Bridges.switchCadlag S hS.1 j).mono (fun _ hw t => (hw t).1))
  have hOrig : ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j →
      let T := S.hold 0 ω
      let l := leftLim (fun s : ℝ => π.L s.toNNReal ω) (T:ℝ)
      let r := leftLim (fun s : ℝ => π.R s.toNNReal ω) (T:ℝ)
      (∀ t,F (t,Y ω) = π.L (T+t) ω-l ∧ G (t,Y ω) = π.R (T+t) ω-r) ∧
      Monotone (fun t => L0 (t,Y ω)) ∧ Monotone (fun t => R0 (t,Y ω)) ∧
      0 ≤ L0 (0,Y ω) ∧ 0 ≤ R0 (0,Y ω) ∧
      ∀ t, 0 ≤ y (Y ω).1+OX t (Y ω)-L0 (t,Y ω)+R0 (t,Y ω) := by
    filter_upwards [hTail,hPath i,hπ.1.2.2,hπ.2.1,hShift] with ω ho hp hP hU hX
    intro hj
    let T := S.hold 0 ω
    have H₁ := Mata2024.Bridges.stieltjesTailPolicyMeasure (fun t => π.L t ω)
      hP.1 hP.2.2.1 hP.2.2.2.2.1 T (hp.2.1 0).1
    have H₂ := Mata2024.Bridges.stieltjesTailPolicyMeasure (fun t => π.R t ω)
      hP.2.1 hP.2.2.2.1 hP.2.2.2.2.2 T (hp.2.1 0).1
    have eL := funext (fun t => ((ho hj).2 t).1)
    have eR := funext (fun t => ((ho hj).2 t).2)
    have C₁ := (Mata2024.Bridges.rawDyadicRegulatorRegularization (fun t p => L0 (t,p))
      (fun t => hL0.comp (measurable_const.prodMk measurable_id))).2.2
    have C₂ := (Mata2024.Bridges.rawDyadicRegulatorRegularization (fun t p => R0 (t,p))
      (fun t => hR0.comp (measurable_const.prodMk measurable_id))).2.2
    refine ⟨fun t => ⟨(C₁ (Y ω) t (eL ▸ H₁.2.2.1 t)).trans ((ho hj).2 t).1,
      (C₂ (Y ω) t (eR ▸ H₂.2.2.1 t)).trans ((ho hj).2 t).2⟩,
      eL ▸ H₁.1,eR ▸ H₂.1,?_,?_,?_⟩
    · exact (congrFun eL 0).symm ▸ H₁.2.1
    · exact (congrFun eR 0).symm ▸ H₂.2.1
    intro t
    have Hres := hU (T+t)
    unfold switchReserve at Hres
    change 0 ≤ y (H ω)+OX t (Y ω)-L0 (t,Y ω)+R0 (t,Y ω)
    rw [(ho hj).1,((ho hj).2 t).1,((ho hj).2 t).2]
    have hX' : OX t (Y ω) =
        S.X (T+t) ω-(S.driver (0,i) ω T+S.mark (0,i,j) ω) := congrArg Prod.fst (hX hj t)
    rw [hX']
    linarith
  have HGeom := hRaw (hOrig.mono (fun _ hw h => (hw h).2))
  have hmF : Measurable F := (Mata2024.Bridges.rawDyadicRegulatorRegularization
    (fun t p => L0 (t,p)) (fun t => hL0.comp (measurable_const.prodMk measurable_id))).1
  have hmG : Measurable G := (Mata2024.Bridges.rawDyadicRegulatorRegularization
    (fun t p => R0 (t,p)) (fun t => hR0.comp (measurable_const.prodMk measurable_id))).1
  obtain ⟨a,hmA,hA,hQa⟩ := Mata2024.Bridges.rawSwitchTailCashRepresentation S hS.1 i j Y (Ξ 0)
    (fun z => (O z).2) (measurable_snd.comp hmO)
    (hShift.mono (fun _ hw h t => congrArg Prod.snd (hw h t)))
    (hVis.mono (fun _ hw t => congrArg Prod.snd (hw t))) π.L F hmF
    (hπ.1.2.2.mono (fun _ hw => ⟨hw.1,hw.2.2.1,hw.2.2.2.2.1⟩))
    (hOrig.mono (fun _ hw hj t => ((hw hj).1 t).1))
  obtain ⟨b,hmB,hB,hQb⟩ := Mata2024.Bridges.rawSwitchTailCashRepresentation S hS.1 i j Y (Ξ 0)
    (fun z => (O z).2) (measurable_snd.comp hmO)
    (hShift.mono (fun _ hw h t => congrArg Prod.snd (hw h t)))
    (hVis.mono (fun _ hw t => congrArg Prod.snd (hw t))) π.R G hmG
    (hπ.1.2.2.mono (fun _ hw => ⟨hw.2.1,hw.2.2.2.1,hw.2.2.2.2.2⟩))
    (hOrig.mono (fun _ hw hj t => ((hw hj).1 t).2))
  have hmW : Measurable w := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_coe_nnreal_real.comp measurable_fst)))
  have hPos (c : C) : 0 < w c := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hRfin : (∫⁻ ω in T,w (Y ω).1*b (Y ω) ∂S.Pmap i) < ⊤ := by
    refine lt_of_le_of_lt ?_ hπ.2.2
    unfold switchNPV
    refine (lintegral_mono_ae ?_).trans (lintegral_mono' Measure.restrict_le_self le_rfl)
    filter_upwards [ae_restrict_of_ae hB,ae_restrict_mem hmT] with ω ho ht
    rw [ho ht]
    change ENNReal.ofReal (Real.exp (-S.q i*(S.hold 0 ω:ℝ)))*b (Y ω) ≤ _
    exact le_add_left le_rfl
  have hAdm := Mata2024.Bridges.conditionedSwitchTailAdmissible S hS β hβ i j μ Y hmY (Ξ 0) (hmΞ 0)
    hLaw' y ρ HGeom w hmW hPos b hmB
      (fun c hP => hQb c (hP.2.2.mono (fun _ hw => ⟨hw.2.1,hw.2.2.2.1,hw.2.2.2.2.2⟩))) hRfin
  let l (c : C) := ∫⁻ ω,a (c,Ξ 0 ω) ∂S.Pmap j
  let r (c : C) := ∫⁻ ω,b (c,Ξ 0 ω) ∂S.Pmap j
  have hmℓ : Measurable l := (hmA.comp (measurable_fst.prodMk ((hmΞ 0).comp measurable_snd))).lintegral_prod_right'
  have hmρ : Measurable r := (hmB.comp (measurable_fst.prodMk ((hmΞ 0).comp measurable_snd))).lintegral_prod_right'
  refine ⟨y,l,r,hmy,hmℓ,hmρ,hTail.mono (fun _ hw h => (hw h).1),?_,?_,?_⟩
  · filter_upwards [HGeom,hAdm] with c hG hA
    have eL := hQa c (hG.1.2.2.mono (fun _ hw => ⟨hw.1,hw.2.2.1,hw.2.2.2.2.1⟩))
    have eR := hQb c (hG.1.2.2.mono (fun _ hw => ⟨hw.2.1,hw.2.2.2.1,hw.2.2.2.2.2⟩))
    change l c = switchNPV S j (ρ c).L at eL
    change r c = switchNPV S j (ρ c).R at eR
    rw [eL,eR]
    refine ⟨hA.2.1,hA.1.2.2,?_⟩
    have H := hA.2.2
    unfold switchValue at H
    rw [← EReal.coe_ennreal_toReal hA.2.1.ne,← EReal.coe_ennreal_toReal hA.1.2.2.ne,
      ← EReal.coe_mul,← EReal.coe_sub,EReal.coe_le_coe_iff] at H
    exact H
  · intro P e
    have eP : P = π.L := funext (fun t => funext (e t))
    rw [eP]
    -- The unbounded source integrals are split pathwise; the raw conditional law supplies each tail mean.
    have ht (F : C×U→ℝ≥0∞) (hm : Measurable F) :
        (∫⁻ ω in T,w (Y ω).1*F (Y ω) ∂S.Pmap i) =
          ∫⁻ c,w c*(∫⁻ ω,F (c,Ξ 0 ω) ∂S.Pmap j) ∂μ := by
      let f (z : C×U) := w z.1*F z
      have hmF : Measurable f := (hmW.comp measurable_fst).mul hm
      change (∫⁻ ω,f (Y ω) ∂(S.Pmap i).restrict T) = _
      rw [← lintegral_map hmF hmY,hLaw',lintegral_prod _ hmF.aemeasurable]
      apply lintegral_congr
      intro c
      have e := Mata2024.Bridges.lintegralMappedSections (S.Pmap j) (Ξ 0) (hmΞ 0) F hm c
      have hm' : Measurable (fun u : U => F (c,u)) := hm.comp (measurable_const.prodMk measurable_id)
      change (∫⁻ u,w c*F (c,u) ∂(S.Pmap j).map (Ξ 0)) = _
      rw [lintegral_const_mul _ hm',e]
    let K (ω : Ω) := ∫⁻ t in Ico (0:ℝ) (S.hold 0 ω:ℝ),
      ENNReal.ofReal (Real.exp (-S.q i*t)) ∂pathMeasure (fun s => π.L s ω)
    have hmTail : Measurable (fun ω => w (Y ω).1*a (Y ω)) := (hmW.comp (measurable_fst.comp hmY)).mul (hmA.comp hmY)
    have e : ∀ᵐ ω ∂(S.Pmap i).restrict T,
        (∫⁻ t,ENNReal.ofReal (discount S t.toNNReal ω) ∂pathMeasure (fun s => π.L s ω)) =
          w (Y ω).1*a (Y ω)+K ω := by
      filter_upwards [ae_restrict_of_ae hA,ae_restrict_mem hmT] with ω ho hT
      exact (ho hT).trans (add_comm _ _)
    change (∫⁻ ω, (∫⁻ t,ENNReal.ofReal (discount S t.toNNReal ω) ∂pathMeasure (fun s => π.L s ω))
      ∂(S.Pmap i).restrict T) = _
    rw [lintegral_congr_ae e,lintegral_add_left hmTail,ht a hmA,add_comm]
  · have ht : (∫⁻ ω in T,w (Y ω).1*b (Y ω) ∂S.Pmap i) = ∫⁻ c,w c*r c ∂μ := by
      let f (z : C×U) := w z.1*b z
      have hmF : Measurable f := (hmW.comp measurable_fst).mul hmB
      change (∫⁻ ω,f (Y ω) ∂(S.Pmap i).restrict T) = _
      rw [← lintegral_map hmF hmY,hLaw',lintegral_prod _ hmF.aemeasurable]
      apply lintegral_congr
      intro c
      have e := Mata2024.Bridges.lintegralMappedSections (S.Pmap j) (Ξ 0) (hmΞ 0) b hmB c
      have hm' : Measurable (fun u : U => b (c,u)) := hmB.comp (measurable_const.prodMk measurable_id)
      change (∫⁻ u,w c*b (c,u) ∂(S.Pmap j).map (Ξ 0)) = _
      rw [lintegral_const_mul _ hm',e]
    let K (ω : Ω) := ∫⁻ t in Ico (0:ℝ) (S.hold 0 ω:ℝ),
      ENNReal.ofReal (Real.exp (-S.q i*t)) ∂pathMeasure (fun s => π.R s ω)
    have hmTail : Measurable (fun ω => w (Y ω).1*b (Y ω)) := (hmW.comp (measurable_fst.comp hmY)).mul (hmB.comp hmY)
    have e : ∀ᵐ ω ∂(S.Pmap i).restrict T,
        (∫⁻ t,ENNReal.ofReal (discount S t.toNNReal ω) ∂pathMeasure (fun s => π.R s ω)) =
          w (Y ω).1*b (Y ω)+K ω := by
      filter_upwards [ae_restrict_of_ae hB,ae_restrict_mem hmT] with ω ho hT
      exact (ho hT).trans (add_comm _ _)
    change (∫⁻ ω, (∫⁻ t,ENNReal.ofReal (discount S t.toNNReal ω) ∂pathMeasure (fun s => π.R s ω))
      ∂(S.Pmap i).restrict T) = _
    rw [lintegral_congr_ae e,lintegral_add_left hmTail,ht,add_comm]
