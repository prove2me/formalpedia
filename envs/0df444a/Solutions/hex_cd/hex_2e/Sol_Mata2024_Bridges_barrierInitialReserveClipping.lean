-- Prove2me | solution 1 for Mata2024.Bridges.barrierInitialReserveClipping
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:48:27.549056+00:00
-- url     : https://prove2.me/submissions/6224c500-bd38-4db8-8efd-0c5505afc7ce

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Theorems.hex_e9.hex_f6.Thm_Mata2024_Bridges_singleBarrierCanonicalCash
import Theorems.hex_c5.hex_c6.Thm_Mata2024_Bridges_constantBandCashClipExact
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (b x : ℝ) (hb : Eligible M b) :
    let y := max 0 (min b x)
    let π := barrier M b x
    let ρ := barrier M b y
    ∀ᵐ ω ∂P, ∀ t,
      π.L t ω=ρ.L t ω+max 0 (x-b) ∧ π.R t ω=ρ.R t ω+max 0 (-x) ∧
        reserve M x π t ω=reserve M y ρ t ω := by
  dsimp only
  let y := max 0 (min b x)
  let π := barrier M b x
  let ρ := barrier M b y
  have hX := Mata2024.Bridges.singleBarrierCanonicalCash P F M b x hb
  have hY := Mata2024.Bridges.singleBarrierCanonicalCash P F M b y hb
  filter_upwards [hX,hY] with ω hx hy
  obtain ⟨h0,hp,hB,L,R,_,_,_,hL,hR⟩ := hx
  obtain ⟨_,_,_,U,V,_,_,_,hU,hV⟩ := hy
  have hv : 0≤b := hb.elim (fun h => h.le) (fun h => h.1.symm.le)
  have hxy : x=y+max 0 (x-b)-max 0 (-x) := by
    unfold y
    rcases le_or_gt x 0 with h|h
    · rw [min_eq_right (h.trans hv),max_eq_left h,max_eq_left (sub_nonpos.mpr (h.trans hv)),
        max_eq_right (neg_nonneg.mpr h)]
      ring
    · rcases le_or_gt x b with h'|h'
      · rw [min_eq_right h',max_eq_right h.le,max_eq_left (sub_nonpos.mpr h'),
          max_eq_left (neg_nonpos.mpr h.le)]
        ring
      · rw [min_eq_left h'.le,max_eq_right hv,max_eq_right (sub_nonneg.mpr h'.le),
          max_eq_left (neg_nonpos.mpr h.le)]
        ring
  intro t
  have hf : π.L t ω=ρ.L t ω+max 0 (x-b) ∧ π.R t ω=ρ.R t ω+max 0 (-x) := by
    have H₁ := congrFun hL t
    have H₂ := congrFun hR t
    have H₃ := congrFun hU t
    have H₄ := congrFun hV t
    change π.L t ω=_ at H₁
    change π.R t ω=_ at H₂
    change ρ.L t ω=_ at H₃
    change ρ.R t ω=_ at H₄
    rw [H₁,H₂,H₃,H₄]
    rcases hB with hB|⟨hB,hVar⟩
    · simp only [if_pos hB]
      exact Mata2024.Bridges.constantBandCashClipExact (fun t => M.X t ω) h0 hp b x hB t
    · have hnot : ¬0<b := by simp [hB]
      have hY₀ : y=0 := by simp [y,hB,max_eq_left (min_le_left _ _)]
      simp only [hB,hY₀,sub_zero,neg_zero,max_self,add_zero,lt_irrefl,if_false,max_comm x 0,max_comm (-x) 0,true_and]
  refine ⟨hf.1,hf.2,?_⟩
  unfold reserve
  rw [hf.1,hf.2]
  linarith
