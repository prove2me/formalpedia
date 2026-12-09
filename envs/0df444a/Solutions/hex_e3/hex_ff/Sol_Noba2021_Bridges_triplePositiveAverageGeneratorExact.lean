-- Prove2me | solution 1 for Noba2021.Bridges.triplePositiveAverageGeneratorExact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:09:46.688102+00:00
-- url     : https://prove2.me/submissions/d2fa28ab-97e4-4ce3-b478-bc7e6d76f803

import Theorems.hex_64.hex_87.Thm_Noba2021_Bridges_positiveAverageGeneratorExact
import Theorems.hex_3f.hex_7c.Thm_Noba2021_Bridges_positiveAverageRetainsClass
import Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w d e : ℝ → ℝ) (hw₁ : Cline1 w d) (hw₂ : ¬ BV M → Cline2 w d e)
    (β q ε : ℝ) (hβ : 0<β) (hε : 0<ε) (hw : Slopes w β) :
    let A (f : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, f (y+s))/ε
    let H (y : ℝ) := generator M w d e y-q*w y
    let G := A (A (A w))
    ∀ x≥0, generator M G (deriv G) (iteratedDeriv 2 G) x-q*G x =
      A (A (A H)) x := by
  dsimp only
  let L : ℝ≥0 := ⟨β,hβ.le⟩
  let A (f : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, f (y+s))/ε
  let V := A w
  let U := A V
  let G := A U
  have hwL : LipschitzWith L w := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq,Real.dist_eq]
    exact (Noba2021.Bridges.controlSlopeConsequences w β hβ.le hw).1 x y
  obtain ⟨hV,hVS,hVL,_,_⟩ := Noba2021.Bridges.positiveAverageRetainsClass w β ε hβ hε hw
  obtain ⟨hU,hUS,hUL,_,_⟩ := Noba2021.Bridges.positiveAverageRetainsClass V β ε hβ hε hVS
  let H (y : ℝ) := generator M w d e y-q*w y
  have hVh := Noba2021.Bridges.positiveAverageGeneratorExact M hBig w d e hw₁ hw₂ L hwL q ε hε
  have hUh := Noba2021.Bridges.positiveAverageGeneratorExact M hBig V (deriv V) (deriv (deriv V))
    hV.1 (fun _ => hV) L hVL q ε hε
  have hGh := Noba2021.Bridges.positiveAverageGeneratorExact M hBig U (deriv U) (deriv (deriv U))
    hU.1 (fun _ => hU) L hUL q ε hε
  let J (f : ℝ → ℝ) (y : ℝ) := generator M f (deriv f) (deriv (deriv f)) y-q*f y
  have hAcong (f g : ℝ → ℝ) (y : ℝ) (hy : 0≤y) (h : ∀ z≥0, f z=g z) : A f y=A g y := by
    unfold A
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by linarith : ε≤2*ε)] at hs
    exact h _ (by linarith [hs.1])
  intro x hx
  have h1 (y : ℝ) (hy : 0≤y) : J V y=A H y := (hVh y hy).2
  have h2 (y : ℝ) (hy : 0≤y) : J U y=A (J V) y := (hUh y hy).2
  have h3 : J G x=A (J U) x := (hGh x hx).2
  have hD : iteratedDeriv 2 G=deriv (deriv G) := by
    rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
  change generator M G (deriv G) (iteratedDeriv 2 G) x-q*G x=A (A (A H)) x
  rw [hD]
  change J G x=A (A (A H)) x
  rw [h3,hAcong (J U) (A (J V)) x hx h2]
  exact hAcong _ _ x hx (fun y hy => hAcong _ _ y hy h1)
