-- Prove2me | Theorems.hex_05.hex_77.Thm_Mata2024_Bridges_modelPairCumulativeCashRealSandwich
-- name    : Mata2024.Bridges.modelPairCumulativeCashRealSandwich
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:54:53.280019+00:00
-- url     : https://prove2.me/theorems/057718fe-eaed-5b76-9e4a-b17324d52ecd
-- title:
--   modelPairCumulativeCashRealSandwich
-- statement:
--   For two actual widths, the normalized cash gaps are squeezed between the associated real episode counts.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section
open scoped Classical

theorem Mata2024.Bridges.modelPairCumulativeCashRealSandwich {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F)
    (q x a b : ℝ) (hq : 0<q) (ha : 0<a) (hab : a<b)
    (A B C D : ℕ→Ω→WithTop ℝ≥0)
    (hA0 : A 0 = firstAbove (lower M x) a)
    (hC0 : C 0 = firstAbove (lower M x) b)
    (hCycle : ∀ (u : ℝ) (U V : ℕ→Ω→WithTop ℝ≥0), (u=a ∧ U=A ∧ V=B) ∨ (u=b ∧ U=C ∧ V=D) →
      let E (p : ℝ≥0→ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) u ()
      ∀ n, (∀ ω, U n ω=⊤ → V n ω=⊤) ∧ (∀ ω, V n ω=⊤ → U (n+1) ω=⊤) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, U n ω=(s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := E (fun v => M.X (s+v) ω-M.X s ω)
          (V n ω:ℝ≥0∞)=(s:ℝ≥0∞)+L) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, V n ω=(s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := E (fun v => -(M.X (s+v) ω-M.X s ω))
          (U (n+1) ω:ℝ≥0∞)=(s:ℝ≥0∞)+L))
    (hAF : ∀ᵐ ω ∂P, (∀ n, A n ω ≤ B n ω ∧ B n ω ≤ A (n+1) ω) ∧
      ∀ t : ℝ≥0, ∃ N : ℕ, ∀ n ≥ N, (t:WithTop ℝ≥0) < A n ω ∧ (t:WithTop ℝ≥0) < B n ω)
    (hCF : ∀ᵐ ω ∂P, (∀ n, C n ω ≤ D n ω ∧ D n ω ≤ C (n+1) ω) ∧
      ∀ t : ℝ≥0, ∃ N : ℕ, ∀ n ≥ N, (t:WithTop ℝ≥0) < C n ω ∧ (t:WithTop ℝ≥0) < D n ω)
    (L R U V : Ω×ℝ→ℝ)
    (hLR : ∀ᵐ ω ∂P, ∀ t,L (ω,t)=(barrier M a x).L t.toNNReal ω ∧
                           R (ω,t)=(barrier M a x).R t.toNNReal ω)
    (hUV : ∀ᵐ ω ∂P, ∀ t,U (ω,t)=(barrier M b x).L t.toNNReal ω ∧
                           V (ω,t)=(barrier M b x).R t.toNNReal ω) :
    let N (E : ℕ→Ω→WithTop ℝ≥0) (z : Ω×ℝ) :=
      ∑' n, @ite ℝ≥0∞ ((E n z.1:ℝ≥0∞) ≤ (z.2.toNNReal:ℝ≥0∞))
        (LinearOrder.toDecidableLE (α:=ℝ≥0∞) (E n z.1) (z.2.toNNReal:ℝ≥0∞)) 1 0
    let l (z : Ω×ℝ) := (L z-U z)/(b-a)
    let r (z : Ω×ℝ) := (R z-V z)/(b-a)
    ∀ᵐ z ∂P.prod (expMeasure q), (N C z).toReal≤l z ∧ l z≤(N A z).toReal ∧
      (N D z).toReal≤r z ∧ r z≤(N B z).toReal := by sorry
