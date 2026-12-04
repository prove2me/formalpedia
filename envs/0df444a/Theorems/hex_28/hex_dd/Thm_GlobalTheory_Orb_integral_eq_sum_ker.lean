-- Prove2me | Theorems.hex_28.hex_dd.Thm_GlobalTheory_Orb_integral_eq_sum_ker
-- name    : GlobalTheory.Orb.integral_eq_sum_ker
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:39:46.352777+00:00
-- url     : https://prove2.me/theorems/28dd9fa2-3d35-5920-8012-1ab198655eb1
-- title:
--   Orb: integral eq sum ker
-- statement:
--   The Orb construction uses the integral eq sum ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralMulRightOfCompact.lean#L144-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralMulRightOfCompact.lean#L144-L159

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_d3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemCharIdem
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_60.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralMulRightOfCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.SplitWeil GlobalTheory.PRep GlobalTheory.LocGL
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {G Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [Group Q] (μ : Measure G) [μ.IsHaarMeasure] {K : Subgroup G} (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
  {F : G → ℂ}
include ho hc
variable {r : K →* Q} (hr : Function.Surjective r) (hk : IsOpen (r.ker : Set K))
omit hc
include hk

theorem GlobalTheory.Orb.integral_eq_sum_ker [Fintype Q] (hF : Integrable F μ) (h0 : ∀ g ∉ K, F g = 0) :
    ∫ g, F g ∂μ = ∑ q, ∫ x in kerSet r, F ((Function.surjInv hr q : K) * x) ∂μ := by sorry
