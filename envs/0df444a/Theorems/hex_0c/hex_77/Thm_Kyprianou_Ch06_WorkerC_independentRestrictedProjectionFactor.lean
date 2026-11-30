-- Prove2me | Theorems.hex_0c.hex_77.Thm_Kyprianou_Ch06_WorkerC_independentRestrictedProjectionFactor
-- name    : Kyprianou.Ch06.WorkerC.independentRestrictedProjectionFactor
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:53:26.120747+00:00
-- url     : https://prove2.me/theorems/0c772124-4702-4dbc-a215-5b574db1cee9
-- title:
--   Restricted independent marginal factorisation for arbitrary joint projected events
-- statement:
--   Scalar factorisation of each restricted projected marginal law of independent variables implies the corresponding product factorisation for every measurable joint projected event.
-- source:
--   Kyprianou (2006), Theorem 6.10 marked-clock case

import Theorems.hex_7b.hex_ba.Thm_Kyprianou_Ch06_WorkerC_independentRestrictedProjectionProduct
open MeasureTheory Measure ProbabilityTheory Set Function
open scoped ENNReal
set_option autoImplicit false

/-- If each of two independent restricted marginal laws is a scalar multiple
of another restricted law, arbitrary joint projected events factor likewise. -/

theorem Kyprianou.Ch06.WorkerC.independentRestrictedProjectionFactor {Omega A B C D : Type} [MeasurableSpace Omega]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (U : Omega → A) (V : Omega → B) (hU : Measurable U) (hV : Measurable V)
    (hI : IndepFun U V P)
    (f : A → C) (g : B → D) (hf : Measurable f) (hg : Measurable g)
    (E E0 : Set A) (K K0 : Set B)
    (hE : MeasurableSet E) (hE0 : MeasurableSet E0)
    (hK : MeasurableSet K) (hK0 : MeasurableSet K0)
    (p q : ENNReal)
    (h1 : ∀ A : Set C, MeasurableSet A →
      P (U ⁻¹' E ∩ (f ∘ U) ⁻¹' A) = p * P (U ⁻¹' E0 ∩ (f ∘ U) ⁻¹' A))
    (h2 : ∀ B : Set D, MeasurableSet B →
      P (V ⁻¹' K ∩ (g ∘ V) ⁻¹' B) = q * P (V ⁻¹' K0 ∩ (g ∘ V) ⁻¹' B))
    (J : Set (C × D)) (hJ : MeasurableSet J) :
    P ((U ⁻¹' E ∩ V ⁻¹' K) ∩ (fun w => (f (U w),g (V w))) ⁻¹' J) =
      (p*q) * P ((U ⁻¹' E0 ∩ V ⁻¹' K0) ∩ (fun w => (f (U w),g (V w))) ⁻¹' J) := by
  sorry
