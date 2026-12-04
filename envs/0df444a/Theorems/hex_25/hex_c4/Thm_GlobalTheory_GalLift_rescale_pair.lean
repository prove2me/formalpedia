-- Prove2me | Theorems.hex_25.hex_c4.Thm_GlobalTheory_GalLift_rescale_pair
-- name    : GlobalTheory.GalLift.rescale_pair
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:06:39.181319+00:00
-- url     : https://prove2.me/theorems/25c4db3e-7579-56cb-92af-28fde5252e32
-- title:
--   Gal Lift: rescale pair
-- statement:
--   The Gal Lift construction uses the rescale pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjFormsRescale.lean#L50-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjFormsRescale.lean#L50-L70

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_84.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjFormsRescale
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature
open scoped TensorProduct InnerProductSpace
open GlobalTheory.GalLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GalLift
variable {K S V W W' : Type} [Field K] [AddCommGroup S] [Module K S] [AddCommGroup V] [Module K V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup W'] [InnerProductSpace ℂ W']

theorem GlobalTheory.GalLift.rescale_pair [StarRing K] {κ : Type} (b : κ → V) (σ : K →+* ℂ) (c₁ : V →ₛₗ[σ] W)
    (pair : V →ₗ⋆[K] V →ₗ[K] K) (hp : ∀ a a', inner ℂ (c₁ (b a)) (c₁ (b a')) = σ (pair (b a) (b a')))
    {x y : V} (hx : x ∈ Submodule.span (Formalism.DivisionValues.cmMax K) (Set.range b))
    (hy : y ∈ Submodule.span (Formalism.DivisionValues.cmMax K) (Set.range b)) : inner ℂ (c₁ x) (c₁ y) = σ (pair x y) := by sorry
