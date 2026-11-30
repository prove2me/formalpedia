-- Prove2me | Theorems.hex_30.hex_12.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_top_sub_top_5ba90c072fad
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_top_sub_top_5ba90c072fad
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:37:18.097438+00:00
-- url     : https://prove2.me/theorems/30128e40-d564-5501-935f-4f1d7bdb149d
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope top sub top 5ba90c072fad: P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope top sub top 5ba90c072fad
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope top sub top 5ba90c072fad construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope top sub top 5ba90c072fad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesTelescope.lean#L185-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesTelescope.lean#L185-L235

import Mathlib
import Definitions.hex_2d.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesStep
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ATeleSt
import Definitions.hex_9c.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesTelescope
import Theorems.hex_7e.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_top_sub_top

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.LowerBoundFree.StokesTelescope
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {I : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_top_sub_top_5ba90c072fad (hI : IsIntersectionFamily I) {P : Ideal (MRing ι)} {n : ℕ} (hP : IsArithVar P (n + 1))
    {A A' : HermLine ι} (hA : IsSmoothHerm A) (hA' : IsSmoothHerm A') (ha : A'.a = A.a) :
    I P (n + 1) (fun _ => A') - I P (n + 1) (fun _ => A) = ∑ i ∈ Finset.range (n + 1),
      ptsIntegral P (stokesMixPot A A' n i) (fun z => Real.log (A'.h z) - Real.log (A.h z)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«StokesTelescope».«top_sub_top» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_top_sub_top_5ba90c072fad
