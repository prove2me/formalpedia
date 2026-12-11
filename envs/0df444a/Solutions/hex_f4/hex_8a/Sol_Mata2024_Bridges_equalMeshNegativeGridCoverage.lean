-- Prove2me | solution 1 for Mata2024.Bridges.equalMeshNegativeGridCoverage
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:42:25.035125+00:00
-- url     : https://prove2.me/submissions/73d56924-d97a-42c6-86a9-74059f24084c

import Theorems.hex_68.hex_34.Thm_Mata2024_Bridges_equalMeshApproximatesNegative
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hReg : ∀ᵐ ω ∂P, firstBelow M.X 0 ω = 0)
    (T : ℝ≥0) (hT : 0 < T) :
    let B (m : ℕ) : Set Ω := {ω | ∃ k : Fin (2^m+1),
      M.X ((k.val:ℝ≥0)*(T/(2:ℝ≥0)^m)) ω < 0}
    (∀ m, MeasurableSet (B m)) ∧ Monotone B ∧ (⨆ m,P (B m)) = 1 := by
  dsimp only
  let B (m : ℕ) : Set Ω := {ω | ∃ k : Fin (2^m+1),
    M.X ((k.val:ℝ≥0)*(T/(2:ℝ≥0)^m)) ω < 0}
  have hm (m : ℕ) : MeasurableSet (B m) := by
    have H (k : Fin (2^m+1)) : MeasurableSet {ω | M.X ((k.val:ℝ≥0)*(T/(2:ℝ≥0)^m)) ω < 0} :=
      measurableSet_lt ((M.adapted _).mono (F.le _) le_rfl) measurable_const
    exact (MeasurableSet.iUnion H).congr (by ext ω; simp [B])
  have hMo : Monotone B := monotone_nat_of_le_succ (fun m => by
    intro ω hw
    obtain ⟨k,hk⟩ := hw
    have hK : 2*k.val < 2^(m+1)+1 := by
      have h := Nat.le_of_lt_succ k.isLt
      rw [pow_succ]
      omega
    refine ⟨⟨2*k.val,hK⟩,?_⟩
    have H : ((2*k.val:ℕ):ℝ≥0)*(T/(2:ℝ≥0)^(m+1)) =
        (k.val:ℝ≥0)*(T/(2:ℝ≥0)^m) := by
      apply NNReal.coe_injective
      simp only [NNReal.coe_mul,NNReal.coe_div,NNReal.coe_pow,NNReal.coe_natCast,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
      field_simp
    exact H ▸ hk)
  refine ⟨hm,hMo,?_⟩
  rw [← hMo.measure_iUnion]
  have hAll : ∀ᵐ ω ∂P, ω ∈ ⋃ m,B m := by
    filter_upwards [hReg,M.levy.cadlag_ae] with ω ho hc
    have ht : ∃ s<T, M.X s ω < 0 := by
      by_contra! h
      have H : (T:WithTop ℝ≥0) ≤ firstBelow M.X 0 ω := by
        unfold firstBelow
        apply le_sInf
        rintro _ ⟨s,_,hs,rfl⟩
        exact WithTop.coe_le_coe.mpr (le_of_not_gt (fun hst => hs.not_ge (h s hst)))
      exact (by rw [ho] at H; exact (show (0:WithTop ℝ≥0)<T from WithTop.coe_lt_coe.mpr hT).not_ge H)
    obtain ⟨s,hs,hn⟩ := ht
    obtain ⟨m,k,hk⟩ := Mata2024.Bridges.equalMeshApproximatesNegative (fun t => M.X t ω)
      (fun t => (hc t).1) T hT s hs hn
    exact mem_iUnion.mpr ⟨m,k,hk⟩
  have H := ae_iff.mp hAll
  exact (prob_compl_eq_zero_iff (MeasurableSet.iUnion hm)).mp H
