-- Prove2me | Theorems.hex_2b.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RatioDim_isAlgebraic_adjoin_4b1ff576080f
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RatioDim_isAlgebraic_adjoin_4b1ff576080f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:32:11.362888+00:00
-- url     : https://prove2.me/theorems/2b8e8803-c152-5dc4-8e38-f5615509e00b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Ratio Dim is Algebraic adjoin 4b1ff576080f: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Ratio Dim is A
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Ratio Dim is Algebraic adjoin 4b1ff576080f construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Ratio Dim is Algebraic adjoin 4b1ff576080f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsAlgebraicAdjoin.lean#L132-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsAlgebraicAdjoin.lean#L132-L175

import Mathlib
import Definitions.hex_68.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestFurther
import Definitions.hex_ba.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RenameBaseHomogeneousComponent
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_60.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsAlgebraicAdjoin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RatioDim
attribute [local instance] graphIdxFintype
variable {k : Type} [Field k] {N m : ℕ}
variable (W : Ideal (NumbersDVR.MRing (graphIdx N m) k))

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RatioDim_isAlgebraic_adjoin_4b1ff576080f [W.IsPrime] (j : Fin m)
    (hrat : ∀ b : Fin m, ∃ f g : Kleiman.Poly k N, baseRen k N m g ∉ W ∧
      baseRen k N m g * X ⟨Sum.inr (), b⟩ - baseRen k N m f * X ⟨Sum.inr (), j⟩ ∈ W) :
    Algebra.IsAlgebraic (Algebra.adjoin (phi W).range (Set.range fun _ : Unit => eta W j))
      (FractionRing (NumbersDVR.MRing (graphIdx N m) k ⧸ W)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«RatioDim».«isAlgebraic_adjoin» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RatioDim_isAlgebraic_adjoin_4b1ff576080f
