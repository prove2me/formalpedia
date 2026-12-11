-- Prove2me | solution 1 for Mata2024.Bridges.switchCashDPPParts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:56:41.201345+00:00
-- url     : https://prove2.me/submissions/598bc349-54a0-4617-8944-1b538f709956

import Theorems.hex_b2.hex_ed.Thm_Mata2024_Bridges_switchFirstCashDPP
import Theorems.hex_a4.hex_f8.Thm_Mata2024_Bridges_rawSwitchCashFunctional
import Theorems.hex_db.hex_83.Thm_Mata2024_Bridges_switchBarrierCashRawReadback
import Theorems.hex_d7.hex_39.Thm_Mata2024_map_reflection
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (i : E) (x : ℝ) (b : E → ℝ) (hb : Barriers S b)
    (B : E → ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ) (L R : E → ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ≥0∞)
    (hmB : ∀ j, Measurable (B j)) (hmL : ∀ j, Measurable (L j)) (hmR : ∀ j, Measurable (R j))
    (hBR : ∀ (j : E) (u : ℝ) (Y : ℝ≥0→ℝ), Y 0 = 0 → IsCadlag Y →
        (0 < b j ∨ b j = 0 ∧ LocallyBoundedVariationOn Y univ) → ∀ T > (0:ℝ≥0),
        let y (s : ℝ) := if s < 0 then 0 else u+Y s.toNNReal
        let l (s : ℝ≥0) := if 0 < b j then Lst y (b j) (s : ℝ)
          else (variationOnFromTo Y univ 0 s+Y s)/2+max u 0
        let r (s : ℝ≥0) := if 0 < b j then Rst y (b j) (s : ℝ)
          else (variationOnFromTo Y univ 0 s-Y s)/2+max (-u) 0
        B j (T,u,Y) = u+Y T-leftLim (fun s : ℝ => l s.toNNReal) (T:ℝ)+leftLim (fun s : ℝ => r s.toNNReal) (T:ℝ) ∧
        L j (T,u,Y) = (∫⁻ s in Ico (0:ℝ) (T:ℝ), ENNReal.ofReal (Real.exp (-S.q j*s)) ∂pathMeasure l) ∧
        R j (T,u,Y) = (∫⁻ s in Ico (0:ℝ) (T:ℝ), ENNReal.ofReal (Real.exp (-S.q j*s)) ∂pathMeasure r)) :
    let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
    let Dlaw := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
    let μ (j : E) := ((ENNReal.ofReal (S.rate i j / exitRate S i)) • Tlaw).prod (Dlaw.prod (S.jumpLaw i j))
    let w (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := ENNReal.ofReal (Real.exp (-S.q i*(a.1:ℝ)))
    let y (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := B i (a.1,x,a.2.1)+a.2.2
    let V (j : E) (u : ℝ) := switchBarrier S j b u
    (switchNPV S i (V i x).L =
      (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        ((∫⁻ a,L i (a.1,x,a.2.1) ∂μ j) + (∫⁻ a,w a*switchNPV S j (V j (y a)).L ∂μ j)))) ∧
    (switchNPV S i (V i x).R =
      (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        ((∫⁻ a,R i (a.1,x,a.2.1) ∂μ j) + (∫⁻ a,w a*switchNPV S j (V j (y a)).R ∂μ j)))) ∧
    ∀ j, Measurable (fun u => switchNPV S j (V j u).L) ∧
      Measurable (fun u => switchNPV S j (V j u).R) := by
  dsimp only
  let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
  let Dlaw := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
  let μ (j : E) := ((ENNReal.ofReal (S.rate i j / exitRate S i)) • Tlaw).prod (Dlaw.prod (S.jumpLaw i j))
  let w (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := ENNReal.ofReal (Real.exp (-S.q i*(a.1:ℝ)))
  let y (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := B i (a.1,x,a.2.1)+a.2.2
  let V (j : E) (u : ℝ) := switchBarrier S j b u
  let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
  let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
  let state (i : E) (p : U) (n : ℕ) := if n = 0 then i else (p.1 (n-1)).1
  let hold (p : U) (n : ℕ) := (p.1 n).2
  let drv (i : E) (p : U) (n : ℕ) := p.2.1 (n,state i p n)
  let mark (i : E) (p : U) (n : ℕ) :=
    if h : state i p n ≠ state i p (n+1) then p.2.2 ⟨(n,state i p n,state i p (n+1)),h⟩ else 0
  let z (i : E) (x : ℝ) (p : U) : ℕ → ℝ := Nat.rec x (fun n y => B (state i p n) (hold p n,y,drv i p n)+mark i p n)
  let d (i : E) (p : U) (n : ℕ) := ENNReal.ofReal (Real.exp (-(∑ k ∈ Finset.range n,S.q (state i p k)*(hold p k:ℝ))))
  let cash (F : E → ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ≥0∞) (j : E) (u : ℝ) (p : U) :=
    ∑' n,d j p n*F (state j p n) (hold p n,z j u p n,drv j p n)
  let Ξ (ω : Ω) : U :=
    (fun n => (S.state (n+1) ω,S.hold n ω),fun a => S.driver a ω,fun a => S.mark a.val ω)
  have he (j : E) (u : ℝ) :
      switchNPV S j (V j u).L = (∫⁻ ω,cash L j u (Ξ ω) ∂S.Pmap j) ∧
      switchNPV S j (V j u).R = (∫⁻ ω,cash R j u (Ξ ω) ∂S.Pmap j) := by
    have H := (Mata2024.map_reflection S hS β hβ b hb u j).1
    have h := Mata2024.Bridges.switchBarrierCashRawReadback S hS.1 j u b hb (V j u) H B L R hBR
    exact ⟨lintegral_congr_ae (h.mono (fun _ hw => hw.1)),
      lintegral_congr_ae (h.mono (fun _ hw => hw.2))⟩
  have H (F : E → ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ≥0∞) (hmF : ∀ j, Measurable (F j))
      (s : Policy Ω → ℝ≥0→Ω→ℝ)
      (hs : ∀ j u, switchNPV S j (s (V j u)) = (∫⁻ ω,cash F j u (Ξ ω) ∂S.Pmap j)) :
      switchNPV S i (s (V i x)) =
        ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
          ((∫⁻ a,F i (a.1,x,a.2.1) ∂μ j) + (∫⁻ a,w a * switchNPV S j (s (V j (y a))) ∂μ j)) := by
    simp_rw [hs]
    exact Mata2024.Bridges.switchFirstCashDPP S hS.1 B F hmB hmF i x
  refine ⟨H L hmL (fun p => p.L) (fun j u => (he j u).1),H R hmR (fun p => p.R) (fun j u => (he j u).2),?_⟩
  intro j
  letI : IsProbabilityMeasure (S.Pmap j) := (hS.1.2.2.1 j).2.1
  have H := hS.1
  obtain ⟨_,hE,_,hZ,hD,hM,_,_,_,_,_,_,_⟩ := H
  have hmΞ : Measurable Ξ := (measurable_pi_lambda _ (fun n => ((hZ (n+1)).1).prodMk (hZ n).2)).prodMk
    ((measurable_pi_lambda _ (fun a : ℕ×E => hD a.1 a.2)).prodMk
      (measurable_pi_lambda _ (fun a : A => hM a.val.1 a.val.2.1 a.val.2.2)))
  have hm (G : E → ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ≥0∞) (hmG : ∀ j, Measurable (G j)) :
      Measurable (fun u => ∫⁻ ω,cash G j u (Ξ ω) ∂S.Pmap j) :=
    (((Mata2024.Bridges.rawSwitchCashFunctional hE S.q j B G G hmB hmG hmG).1).comp
      (measurable_fst.prodMk (hmΞ.comp measurable_snd))).lintegral_prod_right'
  refine ⟨?_,?_⟩
  · have eq : (fun u => switchNPV S j (V j u).L) = (fun u => ∫⁻ ω,cash L j u (Ξ ω) ∂S.Pmap j) :=
      funext (fun u => (he j u).1)
    rw [eq]; exact hm L hmL
  · have eq : (fun u => switchNPV S j (V j u).R) = (fun u => ∫⁻ ω,cash R j u (Ξ ω) ∂S.Pmap j) :=
      funext (fun u => (he j u).2)
    rw [eq]; exact hm R hmR
