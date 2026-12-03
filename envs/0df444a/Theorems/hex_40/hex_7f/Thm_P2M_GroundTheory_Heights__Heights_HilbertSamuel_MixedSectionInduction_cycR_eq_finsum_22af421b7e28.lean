-- Prove2me | Theorems.hex_40.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MixedSectionInduction_cycR_eq_finsum_22af421b7e28
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_MixedSectionInduction_cycR_eq_finsum_22af421b7e28
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T23:20:04.302463+00:00
-- url     : https://prove2.me/theorems/407f59c7-6903-5be9-84ac-36bafbf9bc7a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Mixed Section Induction cyc R eq finsum 22af421b7e28: P2 M Ground Theory Heights  Heights Hilbert Samuel Mixed Section Induction cyc R eq finsum 22af
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Mixed Section Induction cyc R eq finsum 22af421b7e28 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Mixed Section Induction cyc R eq finsum 22af421b7e28 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMixedSectionStep.lean#L27-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMixedSectionStep.lean#L27-L38

import Mathlib
import Definitions.hex_4c.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMixedSectionStep
import Definitions.hex_93.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionMixed
import Definitions.hex_9b.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsIntegralAgainstPositive
import Definitions.hex_53.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZCombExpand
import Definitions.hex_c1.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionMixed
import Definitions.hex_57.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftNefBig
import Definitions.hex_e0.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZCombLimit
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
import Definitions.hex_ea.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotLtLtOfMemMinimalPrimes
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_cd.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMixedSectionStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
open GroundTheory.Heights₂.Heights.HilbertSamuel.MixedSectionInduction
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
open Classical

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_MixedSectionInduction_cycR_eq_finsum_22af421b7e28 (I : Ideal (MRing ι) → (n : ℕ) → (Fin n → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) → ℝ) (P : Ideal (MRing ι)) {n : ℕ}
    (L : Fin n → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) (s : MRing ι) :
    cycR I P L s = ∑ᶠ W : Ideal (MRing ι), (ReciprocityTheory.ChartRestriction.G.Geo.divCycle P s W : ℝ) *
      (if IsHorizontal W then I W n L else (geoNum n W (fun j => (L j).a) : ℝ) * Real.log (charOf W)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«MixedSectionInduction».«cycR_eq_finsum» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_MixedSectionInduction_cycR_eq_finsum_22af421b7e28
