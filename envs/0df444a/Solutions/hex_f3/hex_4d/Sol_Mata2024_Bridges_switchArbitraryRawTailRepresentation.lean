-- Prove2me | solution 1 for Mata2024.Bridges.switchArbitraryRawTailRepresentation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:56:11.549049+00:00
-- url     : https://prove2.me/submissions/f35d5edc-7b23-46b0-8106-65c49788be89

import Theorems.hex_36.hex_5e.Thm_Mata2024_Bridges_rawAdaptedConditionalSection
import Theorems.hex_d6.hex_e0.Thm_Mata2024_Bridges_rawObservedLeftLimitBefore
import Theorems.hex_e1.hex_6d.Thm_Mata2024_Bridges_stieltjesCoordinateLeftLimit
import Theorems.hex_38.hex_88.Thm_Mata2024_Bridges_rawPathEvaluation
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω E U : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace U] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) (x : ℝ) (π : Policy Ω) (hp : switchAdmissible S i x π)
    (V : ℝ≥0×U → ℝ×E) (hV : Measurable V) (Ξ₀ Ξ₁ : Ω→U)
    (hVis : ∀ᵐ ω ∂S.Pmap j, ∀ t, V (t,Ξ₀ ω) = (S.X t ω,S.H t ω))
    (hShift : ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
      V (t,Ξ₁ ω) = (S.X (S.hold 0 ω+t) ω-
        (S.driver (0,i) ω (S.hold 0 ω)+S.mark (0,i,j) ω),S.H (S.hold 0 ω+t) ω))
    (L R : ℝ≥0×(ℝ≥0→ℝ)→ℝ) (hmL : Measurable L) (hmR : Measurable R)
    (hFirst : ∀ᵐ ω ∂S.Pmap i, ∀ t < S.hold 0 ω,
      π.L t ω = L (t,S.driver (0,i) ω) ∧ π.R t ω = R (t,S.driver (0,i) ω)) :
    let C := ℝ≥0×(ℝ≥0→ℝ)×ℝ
    let H (ω : Ω) : C := (S.hold 0 ω,S.driver (0,i) ω,S.mark (0,i,j) ω)
    ∃ B A : ℝ≥0×(C×U)→ℝ, ∃ y : C→ℝ,
      Measurable B ∧ Measurable A ∧ Measurable y ∧
      (∀ h : C, Adapted (S.Fmap j) (fun t ω => B (t,h,Ξ₀ ω)) ∧
        Adapted (S.Fmap j) (fun t ω => A (t,h,Ξ₀ ω))) ∧
      ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j →
        let T := S.hold 0 ω
        let l := leftLim (fun s : ℝ => π.L s.toNNReal ω) (T:ℝ)
        let r := leftLim (fun s : ℝ => π.R s.toNNReal ω) (T:ℝ)
        y (H ω) = x+S.driver (0,i) ω T+S.mark (0,i,j) ω-l+r ∧
        ∀ t, B (t,H ω,Ξ₁ ω) = π.L (T+t) ω-l ∧
          A (t,H ω,Ξ₁ ω) = π.R (T+t) ω-r := by
  dsimp only
  let C := ℝ≥0×(ℝ≥0→ℝ)×ℝ
  let H (ω : Ω) : C := (S.hold 0 ω,S.driver (0,i) ω,S.mark (0,i,j) ω)
  obtain ⟨ℓ,hmℓ,hℓ⟩ := Mata2024.Bridges.rawObservedLeftLimitBefore L hmL
  obtain ⟨ρ,hmρ,hρ⟩ := Mata2024.Bridges.rawObservedLeftLimitBefore R hmR
  obtain ⟨W,hmW,hW⟩ := Mata2024.Bridges.rawPathEvaluation
  let ls (h : C) := ℓ ((h.1:ℝ),h.2.1)
  let rs (h : C) := ρ ((h.1:ℝ),h.2.1)
  have cut : Measurable (fun h : C => ((h.1:ℝ),h.2.1)) :=
    (measurable_coe_nnreal_real.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have hmLs : Measurable ls := hmℓ.comp cut
  have hmRs : Measurable rs := hmρ.comp cut
  let y (h : C) := x+W (h.1,h.2.1)+h.2.2-ls h+rs h
  have hmY : Measurable y := ((((measurable_const.add (hmW.comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).add
      (measurable_snd.comp measurable_snd)).sub hmLs).add hmRs)
  obtain ⟨B,hmB,haB,hB⟩ := Mata2024.Bridges.rawAdaptedConditionalSection S hS i j π.L hp.1.1
    (hp.1.2.2.mono (fun _ hw => hw.2.2.2.2.1)) V hV Ξ₀ Ξ₁ hVis hShift ls hmLs
  obtain ⟨A,hmA,haA,hA⟩ := Mata2024.Bridges.rawAdaptedConditionalSection S hS i j π.R hp.1.2.1
    (hp.1.2.2.mono (fun _ hw => hw.2.2.2.2.2)) V hV Ξ₀ Ξ₁ hVis hShift rs hmRs
  refine ⟨B,A,y,hmB,hmA,hmY,fun h => ⟨haB h,haA h⟩,?_⟩
  have H₀ := hS
  obtain ⟨_,_,_,_,_,_,hSteps,_,hCad,_,_,_,_⟩ := H₀
  filter_upwards [hB,hA,hFirst,hp.1.2.2,hSteps i,hCad i] with ω hb ha hF hp' hSt hCd
  intro hj
  let T := S.hold 0 ω
  let l := leftLim (fun s : ℝ => π.L s.toNNReal ω) (T:ℝ)
  let r := leftLim (fun s : ℝ => π.R s.toNNReal ω) (T:ℝ)
  have hp0 : 0 < (T:ℝ) := by exact_mod_cast (hSt.2.1 0).1
  obtain ⟨A₀,hA₀,hAE,hAμ⟩ := Noba2021.Bridges.policyRegulatorStieltjes (fun t => π.L t ω)
    hp'.1 hp'.2.2.1 hp'.2.2.2.2.1
  obtain ⟨B₀,hB₀,hBE,hBμ⟩ := Noba2021.Bridges.policyRegulatorStieltjes (fun t => π.R t ω)
    hp'.2.1 hp'.2.2.2.1 hp'.2.2.2.2.2
  have hl : ls (H ω) = l := by
    have H := hℓ (S.driver (0,i) ω) A₀ hA₀ (T:ℝ) (fun s hs =>
      (hAE s).trans (hF s (by exact_mod_cast hs)).1)
    exact H.trans (Mata2024.Bridges.stieltjesCoordinateLeftLimit A₀ (fun s => π.L s ω) hAE _ hp0).symm
  have hr : rs (H ω) = r := by
    have H := hρ (S.driver (0,i) ω) B₀ hB₀ (T:ℝ) (fun s hs =>
      (hBE s).trans (hF s (by exact_mod_cast hs)).2)
    exact H.trans (Mata2024.Bridges.stieltjesCoordinateLeftLimit B₀ (fun s => π.R s ω) hBE _ hp0).symm
  refine ⟨?_,fun t => ⟨?_,?_⟩⟩
  · change x+W (T,S.driver (0,i) ω)+S.mark (0,i,j) ω-ls (H ω)+rs (H ω) = _
    rw [hW _ (fun t => ((hCd 0 i).2 t).1),hl,hr]
  · exact (hb hj t).trans (by rw [hl])
  · exact (ha hj t).trans (by rw [hr])
