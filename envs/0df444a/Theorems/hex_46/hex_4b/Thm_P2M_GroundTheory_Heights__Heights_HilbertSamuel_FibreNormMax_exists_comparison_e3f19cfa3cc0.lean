-- Prove2me | Theorems.hex_46.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormMax_exists_comparison_e3f19cfa3cc0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormMax_exists_comparison_e3f19cfa3cc0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:21:52.577421+00:00
-- url     : https://prove2.me/theorems/464b33f9-2379-5116-bd01-75c41dd57464
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Max exists comparison e3f19cfa3cc0: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Max exists comparison e3f19cfa3cc0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Max exists comparison e3f19cfa3cc0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Max exists comparison e3f19cfa3cc0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreNormMax.lean#L114-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreNormMax.lean#L114-L150

import Mathlib
import Definitions.hex_74.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormMax
import Definitions.hex_2a.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormPullback
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_ad.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedG
import Definitions.hex_2a.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreNormMax
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormMax
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormMax_exists_comparison_e3f19cfa3cc0 {P : Ideal (MRing ι)} (hP : IsMultiHomogIdeal P) {m : ℕ} (e : K → ℕ)
    (L : Fin m → MRing ι) (hL : ∀ j, IsMultiHomog (L j) e)
    (h0 : ∀ z ∈ mcPts P, ∃ j, eval z (map (Int.castRingHom ℂ) (L j)) ≠ 0)
    (a : K → ℤ) (q : ℕ) (b : K → ℕ) (hb : ∀ k, (b k : ℤ) = q * e k - a k) (i : ∀ k, ι k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z ∈ mcPts P,
      (HermLine.ofMetrics (fun k => maxMetric ℂ (ι k)) a).h z * ‖eval z (map (Int.castRingHom ℂ) (secOf i b))‖ ≤
        C * ‖fun j => eval z (map (Int.castRingHom ℂ) (L j))‖ ^ q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreNormMax».«exists_comparison» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormMax_exists_comparison_e3f19cfa3cc0
