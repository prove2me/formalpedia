-- Prove2me | solution 1 for DRCVRP.RCI.twoIndexFlow_to_rvrp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T10:27:07.556479+00:00
-- url     : https://prove2.me/submissions/6e4e821b-212b-4bea-b8df-fe76988b4427

import Mathlib
import Definitions.hex_ed.hex_32.Def_MultistageStochastic_RiskFunctional
import Definitions.hex_73.hex_7a.Def_DRCVRP_RCI_RouteSet
import Definitions.hex_06.hex_90.Def_DRCVRP_RCI_DemandEstimator
import Definitions.hex_4e.hex_48.Def_DRCVRP_RCI_Formulations
import Theorems.hex_15.hex_f1.Thm_DRCVRP_RCI_rvrp_equiv_twoIndexFlow

open MeasureTheory
namespace DRCVRP.RCI

/-- Theorem 1 (ii), p. 722: any solution `x` feasible in 2VF(𝒫) is induced via (3) by a route
set `R` feasible in RVRP(𝒫); every route set inducing `x` equals `R` up to a reordering of the
routes `R_1, …, R_m`; and `x` and `R` attain the same transportation costs.
Standing hypotheses: costs `c(i,j) ≥ 0`, capacity `Q > 0`, `ε ∈ (0,1)`, every `ℙ ∈ 𝒫`
(`Amb`) a probability distribution with `q̃ ≥ 0` `ℙ`-a.s., the worst-case VaR of every customer
set finite (the paper's `d_𝒫` is real valued), and `d_𝒫` subadditive, condition (S). -/
theorem _root_.solution {n m : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ) (hc : ∀ i j, 0 ≤ c i j)
    (Q : ℝ) (hQ : 0 < Q) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (Amb : Set (Measure (Fin n → ℝ))) (hAmb : ∀ P ∈ Amb, IsProbabilityMeasure P)
    (hnonneg : ∀ P ∈ Amb, ∀ᵐ q ∂P, ∀ i, 0 ≤ q i)
    (hbdd : ∀ S : Finset (Fin n), BddAbove ((fun P => MultistageStochastic.valueAtRisk P
      (fun q => ∑ i ∈ S, q i) (1 - ε)) '' Amb))
    (hsub : IsSubadditive Amb ε Q) :
    (∀ x : Fin (n + 1) → Fin (n + 1) → ℕ, TwoIndexFeasible Amb ε Q m x →
      ∃ R : Fin m → List (Fin n), RVRPFeasible Amb ε Q R ∧ inducedFlow R = x ∧
        (∀ R' : Fin m → List (Fin n), IsRouteSet R' → inducedFlow R' = x →
          ∃ σ : Equiv.Perm (Fin m), R' = R ∘ σ) ∧
        flowCost c x = routeSetCost c R) := by
  first
  | exact (fun x => (fun hh1 => ((((DRCVRP.RCI.rvrp_equiv_twoIndexFlow c (fun i j => (hc i j)) Q hQ ε hε0 hε1 Amb hAmb hnonneg (fun S => (hbdd S)) hsub)).2 x) hh1)))
  | (intros; exact (fun x => (fun hh1 => ((((DRCVRP.RCI.rvrp_equiv_twoIndexFlow c (fun i j => (hc i j)) Q hQ ε hε0 hε1 Amb hAmb hnonneg (fun S => (hbdd S)) hsub)).2 x) hh1))))
  | (apply DRCVRP.RCI.rvrp_equiv_twoIndexFlow <;> first | assumption | infer_instance)

end DRCVRP.RCI
