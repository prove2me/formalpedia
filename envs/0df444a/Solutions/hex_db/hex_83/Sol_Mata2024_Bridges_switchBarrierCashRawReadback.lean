-- Prove2me | solution 1 for Mata2024.Bridges.switchBarrierCashRawReadback
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:57:28.787988+00:00
-- url     : https://prove2.me/submissions/958c959f-b151-4bda-af80-06da2780f0b4

import Theorems.hex_b8.hex_61.Thm_Mata2024_Bridges_switchBarrierLegPresentValue
import Theorems.hex_14.hex_d5.Thm_Mata2024_Bridges_switchDriverBoundedVariation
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
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (x : ℝ) (b : E → ℝ) (hb : Barriers S b)
    (π : Policy Ω) (hπ : IsSwitchBarrier S i b x π)
    (B : E → ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ) (L R : E → ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ≥0∞)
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
    let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
    let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
    let state (p : U) (n : ℕ) := if n = 0 then i else (p.1 (n-1)).1
    let hold (p : U) (n : ℕ) := (p.1 n).2
    let drv (p : U) (n : ℕ) := p.2.1 (n,state p n)
    let mark (p : U) (n : ℕ) :=
      if h : state p n ≠ state p (n+1) then p.2.2 ⟨(n,state p n,state p (n+1)),h⟩ else 0
    let z (x : ℝ) (p : U) : ℕ → ℝ := Nat.rec x (fun n y => B (state p n) (hold p n,y,drv p n)+mark p n)
    let d (p : U) (n : ℕ) := ENNReal.ofReal (Real.exp (-(∑ k ∈ Finset.range n,S.q (state p k)*(hold p k:ℝ))))
    let Ξ (ω : Ω) : U :=
      (fun n => (S.state (n+1) ω,S.hold n ω),fun a => S.driver a ω,fun a => S.mark a.val ω)
    ∀ᵐ ω ∂S.Pmap i,
      (∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω) ∂pathMeasure (fun u => π.L u ω)) =
        (∑' n,d (Ξ ω) n * L (state (Ξ ω) n) (hold (Ξ ω) n,z x (Ξ ω) n,drv (Ξ ω) n)) ∧
      (∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω) ∂pathMeasure (fun u => π.R u ω)) =
        (∑' n,d (Ξ ω) n * R (state (Ξ ω) n) (hold (Ξ ω) n,z x (Ξ ω) n,drv (Ξ ω) n)) := by
  dsimp only
  let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
  let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
  let state (p : U) (n : ℕ) := if n = 0 then i else (p.1 (n-1)).1
  let hold (p : U) (n : ℕ) := (p.1 n).2
  let drv (p : U) (n : ℕ) := p.2.1 (n,state p n)
  let mark (p : U) (n : ℕ) :=
    if h : state p n ≠ state p (n+1) then p.2.2 ⟨(n,state p n,state p (n+1)),h⟩ else 0
  let z (x : ℝ) (p : U) : ℕ → ℝ := Nat.rec x (fun n y => B (state p n) (hold p n,y,drv p n)+mark p n)
  let d (p : U) (n : ℕ) := ENNReal.ofReal (Real.exp (-(∑ k ∈ Finset.range n,S.q (state p k)*(hold p k:ℝ))))
  let Ξ (ω : Ω) : U :=
    (fun n => (S.state (n+1) ω,S.hold n ω),fun a => S.driver a ω,fun a => S.mark a.val ω)
  have H := hS
  obtain ⟨_,_,_,_,_,_,hSteps,_,hCad,_,_,_,_⟩ := H
  have hVar :
      ∀ᵐ ω ∂S.Pmap i, ∀ n j, BV (S.single j) → LocallyBoundedVariationOn (S.driver (n,j) ω) univ := by
    refine ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun j => ?_))
    by_cases h : BV (S.single j)
    · exact (Mata2024.Bridges.switchDriverBoundedVariation S hS i j n h).mono (fun _ hw _ => hw)
    · exact ae_of_all _ (fun _ hw => (h hw).elim)
  filter_upwards [Mata2024.Bridges.switchBarrierLegPresentValue S hS i x b hb π hπ,
    hVar,hCad i,hSteps i] with ω hForm hV hC hp
  let J (n : ℕ) := S.state n ω
  let W (n : ℕ) := S.driver (n,J n) ω
  let T (n : ℕ) := S.hold n ω
  let y (n : ℕ) (u : ℝ) (s : ℝ) := if s < 0 then 0 else u+W n s.toNNReal
  let CL (n : ℕ) (u : ℝ) (s : ℝ≥0) := if 0 < b (J n) then Lst (y n u) (b (J n)) (s : ℝ)
    else (variationOnFromTo (W n) univ 0 s+W n s)/2+max u 0
  let CR (n : ℕ) (u : ℝ) (s : ℝ≥0) := if 0 < b (J n) then Rst (y n u) (b (J n)) (s : ℝ)
    else (variationOnFromTo (W n) univ 0 s-W n s)/2+max (-u) 0
  let l (n : ℕ) (u : ℝ) := leftLim (fun s : ℝ => CL n u s.toNNReal) (T n : ℝ)
  let r (n : ℕ) (u : ℝ) := leftLim (fun s : ℝ => CR n u s.toNNReal) (T n : ℝ)
  let Z : ℕ → ℝ := Nat.rec x (fun n u => u+W n (T n)+S.mark (n,J n,J (n+1)) ω-l n u+r n u)
  let D (n : ℕ) := ENNReal.ofReal (Real.exp (-(∑ k ∈ Finset.range n,S.q (J k)*(T k:ℝ))))
  let leg (n : ℕ) (A : ℝ≥0 → ℝ) :=
    ∫⁻ s in Ico (0:ℝ) (T n:ℝ),ENNReal.ofReal (Real.exp (-S.q (J n)*s)) ∂pathMeasure A
  let p := Ξ ω
  have hs (n : ℕ) : state p n = J n := by
    cases n with
    | zero => exact hp.1.symm
    | succ n => rfl
  have hT (n : ℕ) : hold p n = T n := rfl
  have hW (n : ℕ) : drv p n = W n := by change S.driver (n,state p n) ω = _; rw [hs]
  have hM (n : ℕ) : mark p n = S.mark (n,J n,J (n+1)) ω := by
    unfold mark
    rw [hs,hs,dif_pos (hp.2.1 n).2.symm]
  have hBD (n : ℕ) (u : ℝ) :
      B (J n) (T n,u,W n) = u+W n (T n)-l n u+r n u ∧
      L (J n) (T n,u,W n) = leg n (CL n u) ∧
      R (J n) (T n,u,W n) = leg n (CR n u) :=
    hBR (J n) u (W n) (hC n (J n)).1 (hC n (J n)).2
      ((hb (J n)).imp id (fun hz => ⟨hz.1,hV n (J n) hz.2⟩)) (T n) (hp.2.1 n).1
  have hz (n : ℕ) : z x p n = Z n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change B (state p n) (hold p n,z x p n,drv p n)+mark p n =
        Z n+W n (T n)+S.mark (n,J n,J (n+1)) ω-l n (Z n)+r n (Z n)
      rw [ih,hs,hT,hW,hM,(hBD n _).1]
      ring
  have hd (n : ℕ) : d p n = D n := by unfold d D; simp_rw [hs,hT]
  change ((∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω) ∂pathMeasure (fun u => π.L u ω)) =
    ∑' n,d p n*L (state p n) (hold p n,z x p n,drv p n)) ∧
    ((∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω) ∂pathMeasure (fun u => π.R u ω)) =
    ∑' n,d p n*R (state p n) (hold p n,z x p n,drv p n))
  simp_rw [hd,hs,hT,hW,hz,fun n => (hBD n (Z n)).2.1,fun n => (hBD n (Z n)).2.2]
  exact hForm
