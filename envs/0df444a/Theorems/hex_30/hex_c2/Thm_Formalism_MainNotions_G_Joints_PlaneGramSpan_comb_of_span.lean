-- Prove2me | Theorems.hex_30.hex_c2.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_comb_of_span
-- name    : Formalism.MainNotions.G.Joints.PlaneGramSpan.comb_of_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:14:40.892447+00:00
-- url     : https://prove2.me/theorems/30c21332-7185-50d1-9410-5557cca4a6fa
-- title:
--   Plane Gram Span: comb of span
-- statement:
--   The Plane Gram Span construction uses the comb of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrSpanG.lean#L361-L370
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrSpanG.lean#L361-L370

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_89.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardFilterValLt
import Definitions.hex_5f.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrSpanG
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.PlaneGramSpan
open Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.G.Joints.PlaneGramSpan.comb_of_span {ι : Type} [Fintype ι] {σ : Type} (Ψ0 : ι → MvPolynomial σ O) (s : Set ι)
    (F0 : MvPolynomial σ O) (h : F0 ∈ Submodule.span O (Ψ0 '' s)) :
    ∃ l : ι → O, (∀ b, l b ≠ 0 → b ∈ s) ∧ MvPolynomial.map (algebraMap O (KK O)) F0 =
      ∑ b, algebraMap O (KK O) (l b) • MvPolynomial.map (algebraMap O (KK O)) (Ψ0 b) := by sorry
