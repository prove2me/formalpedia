-- Prove2me | Theorems.hex_2e.hex_ab.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportInt_integrable_coef_of
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.TransportInt.integrable_coef_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:10:41.640711+00:00
-- url     : https://prove2.me/theorems/2eab7bb3-02c0-550d-baec-06ae3d235046
-- title:
--   Transport Int: integrable coef of
-- statement:
--   The Transport Int construction uses the integrable coef of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/TransportInt.lean#L163-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/TransportInt.lean#L163-L266

import Definitions.hex_cd.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_Transport
import Definitions.hex_7d.hex_d0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_IfaceSt
import Definitions.hex_a8.hex_0c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ProductBoundOfFactorBounds
import Definitions.hex_4a.hex_51.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LholClmEventually
import Definitions.hex_5c.hex_4b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportIntA
import Definitions.hex_12.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportInt
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open Formalism.QuantumDeterminants
open ReciprocityTheory.ChartRestriction.DS.Lap.TransportInt

theorem ReciprocityTheory.ChartRestriction.DS.Lap.TransportInt.integrable_coef_of (hIS : S0.IntSStatement) (hDD : DecDerivStatement)
    {k r : ℕ} (hk : 1 ≤ k) {ε : Fin (2 * r + k + 1) → Bool}
    {lam : Fin (2 * r + k + 1) → ℝ} {h : ℝ} (hgap : GapLap ε lam h) {u : Fin k → ℝ}
    {Vp : Type*} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp]
    (T : S7.KType ε (lowK ε lam)) {μ : Fin (2 * r + k + 1) → ℤ} (hμ : S7.IsMu lam μ)
    {P : Mat k r} (hP : Formalism.MainNotions.S.IsCayley k r ε P)
    {z : Fin (2 * r + k + 1) → ℂ} {c : Fin r → ℂ} {π : Mat k r → (Vp →L[ℂ] Vp)} {μW μN : Measure (Mt k r)}
    (hB : IsBData z c u π μW μN) (v₁ v₂ : T.V) (ξ : Vp) {x₀ x : Mat k r}
    (hx₀ : x₀ ∈ UH (Hpk k r)) (hx : x ∈ UH (Hpk k r)) :
    Integrable (fun p : Mt k r × Mt k r =>
      psiCoef T μ P v₁ v₂ (x₀⁻¹ * (Matrix.of p.1 * Matrix.of p.2 * x)) •
        chiInv (Formalism.MainNotions.S.psiGen k r z c) π (Matrix.of p.1) (Matrix.of p.2) ξ) (μW.prod μN) := by sorry
