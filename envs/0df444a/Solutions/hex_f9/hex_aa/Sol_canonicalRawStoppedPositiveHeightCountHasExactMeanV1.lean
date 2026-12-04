-- Prove2me | solution 1 for canonicalRawStoppedPositiveHeightCountHasExactMeanV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T23:58:02.237385+00:00
-- url     : https://prove2.me/submissions/ce5e9c3f-c48a-480d-b97d-b2a078cf45f9

import Theorems.hex_22.hex_05.Thm_canonicalIndependentLifetimeSelectedMarkCountMeanV1
import Theorems.hex_69.hex_67.Thm_canonicalSurvivingRealJumpCountEqualsPointAtomIndicatorsV1
import Theorems.hex_34.hex_00.Thm_rawStoppedBivariateCountAgreesWithRealLeftLimitCountV1
import Theorems.hex_75.hex_d2.Thm_stoppedNonnegativePathLeftSupMatchesFiniteLeftLimitV1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.NNReal.Lemmas

open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch05
open scoped NNReal Topology ENNReal Classical
set_option autoImplicit false

/-- The raw stopped path of a canonical Poisson ladder, with an
independent lifetime, has the exact compensator mean for its selected
positive-height jumps. The mark realization is used in both directions. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (nu : Measure (ℝ × ℝ)) [SigmaFinite nu]
    (K : ℕ → Ω → ℕ) (Z : ℕ → ℕ → Ω → ℝ × (ℝ × ℝ))
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod nu) Q)
    (mu : Measure (WithTop NNReal)) [IsProbabilityMeasure mu]
    (X Y : NNReal → Ω → ℝ)
    (h0 : ∀ w, X 0 w = 0 ∧ Y 0 w = 0)
    (hPaths : ∀ᵐ w ∂Q, Monotone (fun s => X s w) ∧ Monotone (fun s => Y s w))
    (hDistinct : ∀ᵐ w ∂Q, ∀ i j : ℕ × ℕ, i.2 < K i.1 w → j.2 < K j.1 w →
      (Z i.1 i.2 w).1 = (Z j.1 j.2 w).1 → i = j)
    (hJump : ∀ᵐ w ∂Q,
      (∀ i : ℕ × ℕ, i.2 < K i.1 w → 0 < (Z i.1 i.2 w).1 →
        let s := (Z i.1 i.2 w).1.toNNReal
        (X s w-Function.leftLim (fun r => X r w) s,
          Y s w-Function.leftLim (fun r => Y r w) s) = (Z i.1 i.2 w).2) ∧
      (∀ s : NNReal, 0 < s → 0 < Y s w-Function.leftLim (fun r => Y r w) s →
        ∃ i : ℕ × ℕ, i.2 < K i.1 w ∧ (Z i.1 i.2 w).1 = (s:ℝ)))
    (At : Set NNReal) (Ah : Set ℝ) (ht : MeasurableSet At) (hh : MeasurableSet Ah)
    (hpos : ∀ v ∈ Ah, 0 < v) (h : NNReal) (eta : ℝ)
    (hLife : ∀ s : NNReal, mu (Ioi (s:WithTop NNReal)) =
      ENNReal.ofReal (Real.exp (-eta*(s:ℝ)))) :
    let T := (fun s : NNReal => (s:ℝ)) '' At
    let H := (fun s : NNReal => (s:ℝ)) ⁻¹' Ah
    let p (z : Ω × WithTop NNReal) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < z.2 then ((X s z.1).toNNReal,(Y s z.1).toNNReal) else (⊤,⊤)
    let rawCount (a : NNReal → WithTop NNReal × WithTop NNReal) :=
      let xl (s : NNReal) := ⨆ r : NNReal, if r < s then (a r).1 else ⊥
      let yl (s : NNReal) := ⨆ r : NNReal, if r < s then (a r).2 else ⊥
      ∑' s : NNReal, if 0 < s ∧ s ≤ h ∧ (a s).1 ≠ ⊤ ∧ (a s).2 ≠ ⊤ ∧
        xl s ≠ ⊤ ∧ yl s ≠ ⊤ ∧
        (a s).1.untopD 0 - (xl s).untopD 0 ∈ At ∧
        (a s).2.untopD 0 - (yl s).untopD 0 ∈ H then (1:ENNReal) else 0
    (∫⁻ z : Ω × WithTop NNReal, rawCount (p z) ∂(Q.prod mu)) =
      (∫⁻ s : ℝ in Ioc 0 (h:ℝ), ENNReal.ofReal (Real.exp (-eta*s)) ∂volume) *
        nu (T ×ˢ Ah) := by
  classical
  dsimp only
  let T := (fun s : NNReal => (s:ℝ)) '' At
  have hT : MeasurableSet T := by
    have he : T = Ici (0:ℝ) ∩ (fun u : ℝ => u.toNNReal) ⁻¹' At := by
      ext u
      constructor
      · rintro ⟨a,ha,rfl⟩
        exact ⟨NNReal.zero_le_coe,by simpa using ha⟩
      · rintro ⟨hu,ha⟩
        exact ⟨u.toNNReal,ha,Real.coe_toNNReal _ hu⟩
    rw [he]
    exact measurableSet_Ici.inter (ht.preimage continuous_real_toNNReal.measurable)
  let atomCount (z : Ω × WithTop NNReal) :=
    ∑' i : ℕ × ℕ, if i.2 < K i.1 z.1 ∧ (Z i.1 i.2 z.1).1 ∈ Ioc (0:ℝ) (h:ℝ) ∧
      (Z i.1 i.2 z.1).2 ∈ T ×ˢ Ah ∧ ((Z i.1 i.2 z.1).1.toNNReal:WithTop NNReal) < z.2
      then (1:ENNReal) else 0
  have hmap : MeasurePreserving (Prod.fst : Ω × WithTop NNReal → Ω) (Q.prod mu) Q :=
    measurePreserving_fst
  have hLift (p : Ω → Prop) (hp : ∀ᵐ w ∂Q, p w) :
      ∀ᵐ z ∂(Q.prod mu), p z.1 := by
    rw [ae_iff] at hp ⊢
    obtain ⟨N,hN,hmN,hz⟩ := exists_measurable_superset_of_null hp
    apply measure_mono_null (preimage_mono hN)
    rw [← Measure.map_apply hmap.measurable hmN,hmap.map_eq,hz]
  calc
    _ = ∫⁻ z, atomCount z ∂(Q.prod mu) := by
      apply lintegral_congr_ae
      filter_upwards [hLift _ hPaths,hLift _ hJump,hLift _ hDistinct] with z hP hJ hInj
      let f (r : NNReal) := X r z.1
      let g (r : NNReal) := Y r z.1
      have hLeft (s : NNReal) (_hs : 0 < s) :
          Tendsto f (𝓝[<] s) (𝓝 (Function.leftLim f s)) ∧
          Tendsto g (𝓝[<] s) (𝓝 (Function.leftLim g s)) :=
        ⟨hP.1.tendsto_leftLim s,hP.2.tendsto_leftLim s⟩
      have hRaw := rawStoppedBivariateCountAgreesWithRealLeftLimitCountV1
        f g z.2 (h0 z.1).1 (h0 z.1).2 hP.1 hP.2
        (Function.leftLim f) (Function.leftLim g) hLeft h At Ah
        (fun a y s hs hD hL hm =>
          stoppedNonnegativePathLeftSupMatchesFiniteLeftLimitV1 a z.2 y s hs hD hL hm)
      exact hRaw.trans (canonicalSurvivingRealJumpCountEqualsPointAtomIndicatorsV1
        K Z z.1 f g z.2 T Ah hT hh hpos h hInj hJ.1 hJ.2)
    _ = _ := by
      convert canonicalIndependentLifetimeSelectedMarkCountMeanV1
        Q nu K Z hd mu (T ×ˢ Ah) (hT.prod hh) h eta hLife using 1 <;>
        apply lintegral_congr <;> intro z <;> (try dsimp only [atomCount]) <;>
        apply tsum_congr <;> intro i <;> split_ifs <;> rfl
