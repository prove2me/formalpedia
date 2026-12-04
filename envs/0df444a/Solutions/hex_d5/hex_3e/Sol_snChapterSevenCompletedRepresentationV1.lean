-- Prove2me | solution 1 for snChapterSevenCompletedRepresentationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:09:44.646726+00:00
-- url     : https://prove2.me/submissions/41ceac2a-1087-4785-a1d2-2e9684e132b3

import Theorems.hex_d9.hex_d7.Thm_Kyprianou_Ch06_Bridges_spectrallyNegativeSourceToAvram
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch06 AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (b : ℝ) (sigma2 : NNReal) (nu : Measure ℝ)
    (psi : ℝ → ℝ) (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hnegOpen : nu (Ioi (0 : ℝ)) = 0)
    (hLaplace : ∀ q : ℝ, 0 ≤ q →
      (∫ w, Real.exp (q * X 1 w) ∂P) = Real.exp (psi q)) :
    ∃ F : Filtration NNReal (inferInstance : MeasurableSpace (NullMeasurableSpace Omega P)),
    ∃ L : SpectrallyNegativeLevy P.completion F,
      (∀ᵐ w ∂P.completion, ∀ t, L.X t w = X t w) ∧
      (∀ q : ℝ, 0 ≤ q → L.ψ q = psi q) := by
  have hneg : nu (Ici (0 : ℝ)) = 0 := by
    rw [show Ici (0 : ℝ) = Ioi 0 ∪ {0} from by ext x; simp [le_iff_eq_or_lt,or_comm]]
    exact le_antisymm ((measure_union_le (Ioi 0) {0}).trans (by rw [hnegOpen,hTriplet.1,zero_add])) bot_le
  let Y : NNReal → NullMeasurableSpace Omega P → ℝ := fun t w => X t w
  let _ : IsProbabilityMeasure P.completion := ⟨show P univ = 1 from measure_univ⟩
  have hId : @Measurable (NullMeasurableSpace Omega P) Omega inferInstance mOmega
      (fun w => w) := fun _ hs => hs.nullMeasurableSet
  have hmap : @Measure.map (NullMeasurableSpace Omega P) Omega inferInstance mOmega
      (fun w => w) P.completion = P := by
    ext A hA
    rw [Measure.map_apply hId hA]
    rfl
  have hY : IsRealLevyProcess P.completion Y := by
    refine ⟨fun t _ hs => ((hX.1 t) hs).nullMeasurableSet, hX.2.1, ?_, hX.2.2.2.1, hX.2.2.2.2⟩
    intro s t
    have hm (f : Omega → ℝ) (hf : Measurable f) :
        P.completion.map (fun w : NullMeasurableSpace Omega P => f w) = P.map f := by
      ext A hA
      have hfc : Measurable (fun w : NullMeasurableSpace Omega P => f w) :=
        fun _ hs => (hf hs).nullMeasurableSet
      rw [Measure.map_apply hfc hA, Measure.map_apply hf hA]
      rfl
    change P.completion.map (fun w : NullMeasurableSpace Omega P => X (s+t) w - X s w) =
      P.completion.map (fun w : NullMeasurableSpace Omega P => X t w)
    exact (hm (fun w : Omega => X (s+t) w - X s w)
      ((hX.1 (s+t)).sub (hX.1 s))).trans
      ((hX.2.2.1 s t).trans (hm (X t) (hX.1 t)).symm)
  have hYC : IsLevyKhintchineTriplet P.completion Y b sigma2 nu := by
    refine ⟨hTriplet.1, hTriplet.2.1, hTriplet.2.2.1, ?_⟩
    intro t theta
    have ht := hX.1 t
    have hm : Measurable (fun w : Omega =>
        Complex.exp (Complex.I * (↑(theta * X t w) : ℂ))) := by
      fun_prop
    have hi := integral_map hId.aemeasurable
      (show AEStronglyMeasurable (fun w : Omega =>
        Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)))
        (@Measure.map (NullMeasurableSpace Omega P) Omega inferInstance mOmega
          (fun w => w) P.completion) from
          hm.aestronglyMeasurable)
    rw [hmap] at hi
    change (∫ w : NullMeasurableSpace Omega P,
      Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)) ∂P.completion) = _
    rw [← hi]
    exact hTriplet.2.2.2 t theta
  obtain ⟨F,L,hEq,hb,hSig,hNu⟩ :=
    Kyprianou.Ch06.Bridges.spectrallyNegativeSourceToAvram
      P.completion Y b sigma2 nu hY hYC hneg
  refine ⟨F,L,hEq,?_⟩
  intro q hq
  have hm : Measurable (fun w : Omega => Real.exp (q * X 1 w)) :=
    (measurable_const.mul (hX.1 1)).exp
  have hi := integral_map hId.aemeasurable
    (show AEStronglyMeasurable (fun w : Omega => Real.exp (q * X 1 w))
      (@Measure.map (NullMeasurableSpace Omega P) Omega inferInstance mOmega
        (fun w => w) P.completion) from hmap ▸ hm.aestronglyMeasurable)
  rw [hmap] at hi
  have hc : (∫ w, Real.exp (q * L.X 1 w) ∂P.completion) =
      ∫ w : Omega, Real.exp (q * X 1 w) ∂P := by
    rw [hi]
    apply integral_congr_ae
    filter_upwards [hEq] with w hw
    rw [hw 1]
  apply Real.exp_injective
  calc
    Real.exp (L.ψ q) = (∫ w, Real.exp (q * L.X 1 w) ∂P.completion) := by
      simpa [SpectrallyNegativeLevy.ψ] using (L.laplace 1 q hq).2.symm
    _ = _ := hc.trans (hLaplace q hq)
