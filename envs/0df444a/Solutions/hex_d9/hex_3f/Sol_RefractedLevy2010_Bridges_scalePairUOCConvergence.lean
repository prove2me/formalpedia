-- Prove2me | solution 1 for RefractedLevy2010.Bridges.scalePairUOCConvergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:50:34.67102+00:00
-- url     : https://prove2.me/submissions/f601e3e3-83fb-4c62-8bc6-d45a51e6ba74

import Theorems.hex_c4.hex_7c.Thm_RefractedLevy2010_Bridges_bvScaleOriginExact
import Theorems.hex_76.hex_7c.Thm_RefractedLevy2010_Bridges_shiftedScaleOrigin
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
import Theorems.hex_5c.hex_3c.Thm_RefractedLevy2010_Bridges_levyExponentUOCPositiveTail
import Theorems.hex_f6.hex_6f.Thm_RefractedLevy2010_Bridges_scalePairRootDomains
import Theorems.hex_c1.hex_39.Thm_RefractedLevy2010_Bridges_scalePointwiseFromExponentLimit
import Theorems.hex_64.hex_c2.Thm_RefractedLevy2010_Bridges_scaleOriginExactWithoutStanding
import Theorems.hex_70.hex_d8.Thm_RefractedLevy2010_Bridges_spatialMonotoneScaleLocalUniform

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 600000

private theorem toGenericScale {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction X q W) : IsScale X.ψ q W :=
  ⟨hW.1,hW.2.1,hW.2.2.1,hW.2.2.2.1,fun θ hθ hqθ => by
    simpa only [neg_mul] using hW.2.2.2.2 θ hθ hqθ⟩

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : Standing X δ) (hUBV : ¬ X.BoundedVariation)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ) (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (hA : StrongApprox X Xn δ) (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (Wn Vn : ℕ → ℝ → ℝ) (hWn : ∀ n, IsScaleFunction (Xn n) q (Wn n))
    (hVn : ∀ n, IsScale (fun θ => (Xn n).ψ θ-δ*θ) q (Vn n)) :
    (∀ x : ℝ, Tendsto (fun n => Wn n x) atTop (𝓝 (W x))) ∧
    (∀ x : ℝ, Tendsto (fun n => Vn n x) atTop (𝓝 (V x))) ∧
    (∀ K : Set ℝ, K ⊆ Ici 0 → IsCompact K →
      TendstoUniformlyOn Wn W atTop K ∧ TendstoUniformlyOn Vn V atTop K) := by
  classical
  obtain ⟨Y,hY,hsY,hνY,hψY,hdY⟩ := Bridges.subtractDeterministicDrift X δ
  choose Yn hYn hsYn hνYn hψYn hdYn using
    (fun n => Bridges.subtractDeterministicDrift (Xn n) δ)
  have hYub : ¬ Y.BoundedVariation := by
    simpa only [SpectrallyNegativeLevy.BoundedVariation,hsY,hνY] using hUBV
  have hYnBV (n : ℕ) : (Yn n).BoundedVariation := by
    simpa only [SpectrallyNegativeLevy.BoundedVariation,hsYn n,hνYn n] using (hA.1 n).1
  have hDX (n : ℕ) : 0 < (Xn n).drift :=
    (hA.1 n).2.1.trans ((hA.1 n).2.2 (hA.1 n).1)
  have hDY (n : ℕ) : 0 < (Yn n).drift := by
    rw [hdYn n]
    exact sub_pos.mpr ((hA.1 n).2.2 (hA.1 n).1)
  have hXpos : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun h => hUBV h.1
  have hYpos : ¬ (Y.BoundedVariation ∧ Y.drift ≤ 0) := fun h => hYub h.1
  have hXnpos (n : ℕ) : ¬ ((Xn n).BoundedVariation ∧ (Xn n).drift ≤ 0) :=
    fun h => (hDX n).not_ge h.2
  have hYnpos (n : ℕ) : ¬ ((Yn n).BoundedVariation ∧ (Yn n).drift ≤ 0) :=
    fun h => (hDY n).not_ge h.2
  have hYA : UniformOnCompacts P (fun n => (Yn n).X) Y.X := by
    intro T
    filter_upwards [hA.2.1 T] with ω hω
    intro ε hε
    obtain ⟨N,hN⟩ := hω ε hε
    refine ⟨N,fun n hn t ht => ?_⟩
    simpa only [hYn n t ω,hY t ω,sub_sub_sub_cancel_right] using hN n hn t ht
  obtain ⟨hRX,hLX⟩ := Bridges.levyExponentUOCPositiveTail X 𝓕n Xn hXpos hXnpos hA.2.1
  obtain ⟨hRY,hLY⟩ := Bridges.levyExponentUOCPositiveTail Y 𝓕n Yn hYpos hYnpos hYA
  have hDom := Bridges.scalePairRootDomains X δ q hδ hq.le
  have hDomn (n : ℕ) := Bridges.scalePairRootDomains (Xn n) δ q (hA.1 n).2 hq.le
  have hψE : Y.ψ = fun θ => X.ψ θ-δ*θ := funext hψY
  have hψEn (n : ℕ) : (Yn n).ψ = fun θ => (Xn n).ψ θ-δ*θ := funext (hψYn n)
  have hx (t : ℝ) (ht : 0 < t) : Tendsto (fun n => Wn n t) atTop (𝓝 (W t)) := by
    let s := max 1 (Phi X.ψ q+1)
    have hsp : Phi X.ψ q < s := by dsimp [s]; linarith [le_max_right (1 : ℝ) (Phi X.ψ q+1)]
    have hs : 0 ≤ s := zero_le_one.trans (le_max_left _ _)
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.mp (hRX q hq)).2 s hsp)
    have hTail (θ : ℝ) (hθ : s ≤ θ) := (hDom.1.2 θ (hs.trans hθ)).1 (hsp.trans_le hθ)
    exact Bridges.scalePointwiseFromExponentLimit X.ψ (fun n => (Xn n).ψ) q W Wn
      (toGenericScale X q W hW) (fun n => toGenericScale (Xn n) q (Wn n) (hWn n))
      s hs hTail N (fun n hn θ hθ => ((hDomn n).1.2 θ (hs.trans hθ)).1 ((hN n hn).trans_le hθ))
      (fun θ hθ => hLX θ (hs.trans hθ) (hq.trans (hTail θ hθ))) t ht
  have hVY : IsScale Y.ψ q V := by rwa [hψE]
  have hVYn (n : ℕ) : IsScale (Yn n).ψ q (Vn n) := by rw [hψEn]; exact hVn n
  have hDomY : IsScaleTransformDomainBridge Y.ψ q := by rw [hψE]; exact hDom.2.1
  have hDomYn (n : ℕ) : IsScaleTransformDomainBridge (Yn n).ψ q := by
    rw [hψEn]; exact (hDomn n).2.1
  have hy (t : ℝ) (ht : 0 < t) : Tendsto (fun n => Vn n t) atTop (𝓝 (V t)) := by
    let s := max 1 (Phi Y.ψ q+1)
    have hsp : Phi Y.ψ q < s := by dsimp [s]; linarith [le_max_right (1 : ℝ) (Phi Y.ψ q+1)]
    have hs : 0 ≤ s := zero_le_one.trans (le_max_left _ _)
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.mp (hRY q hq)).2 s hsp)
    have hTail (θ : ℝ) (hθ : s ≤ θ) := (hDomY.2 θ (hs.trans hθ)).1 (hsp.trans_le hθ)
    exact Bridges.scalePointwiseFromExponentLimit Y.ψ (fun n => (Yn n).ψ) q V Vn
      hVY hVYn s hs hTail N (fun n hn θ hθ => ((hDomYn n).2 θ (hs.trans hθ)).1
        ((hN n hn).trans_le hθ)) (fun θ hθ => hLY θ (hs.trans hθ) (hq.trans (hTail θ hθ))) t ht
  have hOriginX := Bridges.scaleOriginExactWithoutStanding X hXpos q hq.le W hW
  have hOriginV := (Bridges.shiftedScaleOrigin X δ q hδ hq.le V hV).2 hUBV
  rw [if_neg hUBV] at hOriginX
  have hW0 : Tendsto (fun n => Wn n 0) atTop (𝓝 (W 0)) := by
    rw [hOriginX]
    refine (tendsto_inv_atTop_zero.comp (hA.2.2 hUBV)).congr fun n => ?_
    exact (Bridges.bvScaleOriginExact (Xn n) q hq.le (hA.1 n).1 (hDX n) (Wn n) (hWn n)).symm
  have hV0 : Tendsto (fun n => Vn n 0) atTop (𝓝 (V 0)) := by
    rw [hOriginV]
    have hDn : Tendsto (fun n => (Yn n).drift) atTop atTop := by
      simp_rw [hdYn]
      exact tendsto_atTop_add_const_right atTop (-δ) (hA.2.2 hUBV)
    refine (tendsto_inv_atTop_zero.comp hDn).congr fun n => ?_
    have hVYn' : IsScaleFunction (Yn n) q (Vn n) := by
      refine ⟨(hVYn n).1,(hVYn n).2.1,(hVYn n).2.2.1,(hVYn n).2.2.2.1,?_⟩
      intro θ hθ hqθ
      simpa only [neg_mul] using (hVYn n).2.2.2.2 θ hθ hqθ
    exact (Bridges.bvScaleOriginExact (Yn n) q hq.le (hYnBV n) (hDY n) (Vn n) hVYn').symm
  have hWa (x : ℝ) : Tendsto (fun n => Wn n x) atTop (𝓝 (W x)) := by
    rcases lt_trichotomy x 0 with h|rfl|h
    · simp only [(hWn _).1 x h,hW.1 x h,tendsto_const_nhds]
    · exact hW0
    · exact hx x h
  have hVa (x : ℝ) : Tendsto (fun n => Vn n x) atTop (𝓝 (V x)) := by
    rcases lt_trichotomy x 0 with h|rfl|h
    · simp only [(hVn _).1 x h,hV.1 x h,tendsto_const_nhds]
    · exact hV0
    · exact hy x h
  refine ⟨hWa,hVa,fun K hK hKC => ⟨?_,?_⟩⟩
  · exact Bridges.spatialMonotoneScaleLocalUniform Wn W hW.2.2.1
      (fun n => (hWn n).2.2.2.1) (fun x _ => hWa x) K hK hKC
  · exact Bridges.spatialMonotoneScaleLocalUniform Vn V hV.2.2.1
      (fun n => (hVn n).2.2.2.1) (fun x _ => hVa x) K hK hKC
