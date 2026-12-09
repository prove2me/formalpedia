-- Prove2me | solution 1 for Noba2021.Bridges.equalReserveRestart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:25:28.108899+00:00
-- url     : https://prove2.me/submissions/e66ab41e-8a5b-438c-84cd-2d0a0e795b7f

import Theorems.hex_e4.hex_a3.Thm_Noba2021_Bridges_restartReflectedPath
import Theorems.hex_e1.hex_64.Thm_Noba2021_Bridges_restartDriverPath
import Theorems.hex_db.hex_84.Thm_Noba2021_Bridges_largerBandCanonicalMatch
import Mathlib
open MeasureTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped Topology
set_option autoImplicit false

theorem solution (Y Z : ℝ → ℝ) (a e s : ℝ) (ha : 0 < a) (hs : 0 ≤ s)
    (hY : ∀ t, ContinuousWithinAt Y (Ici t) t)
    (hYl : ∀ t, ∃ l, Tendsto Y (𝓝[<] t) (𝓝 l))
    (hZ : ∀ t ≥ 0, Z t = Y t+e)
    (L₁ R₁ L₂ R₂ : StieltjesFunction ℝ)
    (h1 : ∀ t, Y t-L₁ t+R₁ t ∈ Icc 0 a)
    (h2 : ∀ t, Z t-L₂ t+R₂ t ∈ Icc 0 a)
    (hU₁ : L₁.measure {t | Y t-L₁ t+R₁ t < a} = 0)
    (hU₂ : L₂.measure {t | Z t-L₂ t+R₂ t < a} = 0)
    (hD₁ : R₁.measure {t | 0 < Y t-L₁ t+R₁ t} = 0)
    (hD₂ : R₂.measure {t | 0 < Z t-L₂ t+R₂ t} = 0)
    (he : Y s-L₁ s+R₁ s = Z s-L₂ s+R₂ s) :
    ∀ t ≥ s, L₁ t-L₁ s = L₂ t-L₂ s ∧ R₁ t-R₁ s = R₂ t-R₂ s := by
  let y (t : ℝ) := Y (max s t)+(-L₁ s+R₁ s)
  let z (t : ℝ) := Z (max s t)+(-L₂ s+R₂ s)
  have heq : y = z := by
    funext t
    dsimp [y,z]
    rw [hZ _ (hs.trans (le_max_left _ _))]
    rw [hZ s hs] at he
    linarith
  obtain ⟨A₁,B₁,hn₁,hp₁,hb₁,hA₁,hB₁⟩ :=
    Noba2021.Bridges.restartReflectedPath Y s a L₁ R₁ h1 hU₁ hD₁
  obtain ⟨A₂,B₂,hn₂,hp₂,hb₂,hA₂,hB₂⟩ :=
    Noba2021.Bridges.restartReflectedPath Z s a L₂ R₂ h2 hU₂ hD₂
  have hc : Y s+(-L₁ s+R₁ s) ∈ Icc 0 a := by convert h1 s using 1 <;> ring
  have hy : PathHyp y a :=
    Noba2021.Bridges.restartDriverPath Y s (-L₁ s+R₁ s) a hs ha hc hY hYl
  have hz : PathHyp z a := heq ▸ hy
  obtain ⟨hLU,hRU⟩ := Noba2021.Bridges.largerBandCanonicalMatch y a hy A₁ B₁
    (fun t ht => (hn₁ t (ht.le.trans hs)).1)
    (fun t ht => (hn₁ t (ht.le.trans hs)).2) hb₁ hA₁ hB₁
  obtain ⟨hLV,hRV⟩ := Noba2021.Bridges.largerBandCanonicalMatch z a hz A₂ B₂
    (fun t ht => (hn₂ t (ht.le.trans hs)).1)
    (fun t ht => (hn₂ t (ht.le.trans hs)).2) hb₂ hA₂ hB₂
  intro t ht
  rw [← (hp₁ t ht).1,← (hp₁ t ht).2,← (hp₂ t ht).1,← (hp₂ t ht).2]
  exact ⟨(congrFun hLU t).trans ((congrArg (fun u => Lst u a t) heq).trans (congrFun hLV t).symm),
    (congrFun hRU t).trans ((congrArg (fun u => Rst u a t) heq).trans (congrFun hRV t).symm)⟩
