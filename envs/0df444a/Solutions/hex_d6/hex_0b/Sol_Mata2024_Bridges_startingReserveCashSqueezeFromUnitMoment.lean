-- Prove2me | solution 1 for Mata2024.Bridges.startingReserveCashSqueezeFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:51:51.37639+00:00
-- url     : https://prove2.me/submissions/cb0df1f8-761b-4449-a376-031f7637b5b8

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_da.hex_f0.Thm_Noba2021_reserve_perturbation
import Theorems.hex_38.hex_5e.Thm_Mata2024_Bridges_positiveBarrierCashFromUnitMoment
import Theorems.hex_23.hex_13.Thm_Noba2021_Bridges_exitPayoffIntegrable
import Theorems.hex_12.hex_4d.Thm_Noba2021_Bridges_perpetualCashMeasurable
import Theorems.hex_59.hex_e6.Thm_Noba2021_Bridges_expectedDiscountedDifference
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Theorems.hex_1e.hex_13.Thm_Noba2021_Bridges_barrierPairDiscountPath
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (q a x y : ℝ) (hq : 0 < q) (ha : 0 < a) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ a) :
    ((y-x)*phiUp M q a x ≤ VL M q y a - VL M q x a ∧
     VL M q y a - VL M q x a ≤ (y-x)*phiUp M q a y) ∧
    ((y-x)*phiDown M q a y ≤ VR M q x a - VR M q y a ∧
     VR M q x a - VR M q y a ≤ (y-x)*phiDown M q a x) := by
  let e := y-x
  have he : 0 ≤ e := sub_nonneg.mpr hxy
  have hey : x+e = y := by dsimp [e]; ring
  have hxe : x+e ≤ a := hey ▸ hy
  let π := barrier M a x
  let ρ := barrier M a y
  let W (b : ℝ) (t : ℝ≥0) (ω : Ω) := b+M.X t ω
  let U (b : ℝ) (ω : Ω) :=
    if firstAbove (W b) a ω < firstBelow (W b) 0 ω then disc q (firstAbove (W b) a ω) else 0
  let D (b : ℝ) (ω : Ω) :=
    if firstBelow (W b) 0 ω < firstAbove (W b) a ω then disc q (firstBelow (W b) 0 ω) else 0
  have hUL (b : ℝ) : Integrable (fun ω => e*U b ω) P :=
    (Noba2021.Bridges.exitPayoffIntegrable M q a b hq.le).1.const_mul e
  have hDL (b : ℝ) : Integrable (fun ω => e*D b ω) P :=
    (Noba2021.Bridges.exitPayoffIntegrable M q a b hq.le).2.const_mul e
  have hnon := (Noba2021.Bridges.discountedTwoExitOrder q hq.le).2.1
  have hnU (b : ℝ) : 0 ≤ᵐ[P] (fun ω => e*U b ω) := by
    refine Eventually.of_forall (fun ω => mul_nonneg he ?_)
    dsimp [U]; split
    · exact (hnon _).1
    · exact le_rfl
  have hnD (b : ℝ) : 0 ≤ᵐ[P] (fun ω => e*D b ω) := by
    refine Eventually.of_forall (fun ω => mul_nonneg he ?_)
    dsimp [D]; split
    · exact (hnon _).1
    · exact le_rfl
  have hπ := (Noba2021.reflection_exists P F M a x (Or.inl ha)).1.1
  have hρ := (Noba2021.reflection_exists P F M a y (Or.inl ha)).1.1
  have hA := Noba2021.Bridges.barrierPairDiscountPath M q a x e hq.le ha hx he hxe
  have hgap := Noba2021.reserve_perturbation P F M a x e ha hx he hxe
  dsimp only at hA hgap
  rw [hey] at hA hgap
  have hregL : ∀ᵐ ω ∂P, Monotone (fun t => π.L t ω) ∧ 0 ≤ π.L 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => π.L s ω) (Ici t) t :=
    hπ.2.2.mono fun _ ho => ⟨ho.1,ho.2.2.1,ho.2.2.2.2.1⟩
  have hregR : ∀ᵐ ω ∂P, Monotone (fun t => ρ.R t ω) ∧ 0 ≤ ρ.R 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => ρ.R s ω) (Ici t) t :=
    hρ.2.2.mono fun _ ho => ⟨ho.2.1,ho.2.2.2.1,ho.2.2.2.2.2⟩
  have hLm := Noba2021.Bridges.perpetualCashMeasurable P π.L
    (fun t => (hπ.1 t).mono (F.le t) le_rfl) hregL q
  have hRm := Noba2021.Bridges.perpetualCashMeasurable P ρ.R
    (fun t => (hρ.2.1 t).mono (F.le t) le_rfl) hregR q
  have hL : ∀ᵐ ω ∂P, Monotone (fun t => π.L t ω) ∧ 0 ≤ π.L 0 ω ∧
      (∀ t, ContinuousWithinAt (fun s => ρ.L s ω) (Ici t) t) ∧
      (∀ t, ContinuousWithinAt (fun s => π.L s ω) (Ici t) t) ∧
      Monotone (fun t => ρ.L t ω-π.L t ω) ∧ 0 ≤ ρ.L 0 ω-π.L 0 ω := by
    filter_upwards [hρ.2.2,hregL,hgap] with ω hr hl hg
    exact ⟨hl.1,hl.2.1,hr.2.2.2.2.1,hl.2.2,hg.1,(hg.2.2 0).1.1⟩
  have hR : ∀ᵐ ω ∂P, Monotone (fun t => ρ.R t ω) ∧ 0 ≤ ρ.R 0 ω ∧
      (∀ t, ContinuousWithinAt (fun s => π.R s ω) (Ici t) t) ∧
      (∀ t, ContinuousWithinAt (fun s => ρ.R s ω) (Ici t) t) ∧
      Monotone (fun t => π.R t ω-ρ.R t ω) ∧ 0 ≤ π.R 0 ω-ρ.R 0 ω := by
    filter_upwards [hπ.2.2,hregR,hgap] with ω hl hr hg
    exact ⟨hr.1,hr.2.1,hl.2.2.2.2.2,hr.2.2,hg.2.1,(hg.2.2 0).2.1.1⟩
  have hxF := (Mata2024.Bridges.positiveBarrierCashFromUnitMoment P F M hM q hq a x ha).2
  have hyF := (Mata2024.Bridges.positiveBarrierCashFromUnitMoment P F M hM q hq a y ha).2
  have E₁ := Noba2021.Bridges.expectedDiscountedDifference P ρ.L π.L q
    (fun ω => e*U x ω) (fun ω => e*U y ω) (hUL x) (hUL y) (hnU x) (hnU y)
    hLm hL (hA.mono fun _ hw => hw.1) hyF.1 hxF.1
  have E₂ := Noba2021.Bridges.expectedDiscountedDifference P π.R ρ.R q
    (fun ω => e*D y ω) (fun ω => e*D x ω) (hDL y) (hDL x) (hnD y) (hnD x)
    hRm hR (hA.mono fun _ hw => hw.2) hxF.2 hyF.2
  dsimp only at E₁ E₂
  rw [integral_const_mul,integral_const_mul] at E₁ E₂
  exact ⟨E₁,E₂⟩
