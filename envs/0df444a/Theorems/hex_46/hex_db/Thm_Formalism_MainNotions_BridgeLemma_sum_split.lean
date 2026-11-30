-- Prove2me | Theorems.hex_46.hex_db.Thm_Formalism_MainNotions_BridgeLemma_sum_split
-- name    : Formalism.MainNotions.BridgeLemma.sum_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:07:05.338454+00:00
-- url     : https://prove2.me/theorems/46dba99b-71c3-4d9f-8ba7-bb4d0ba2f8aa
-- title:
--   Bridge Lemma: sum split
-- statement:
--   The Bridge Lemma construction uses the sum split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SmoothBigCellSectionsExist.lean#L473-L487
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SmoothBigCellSectionsExist.lean#L473-L487

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_54.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalVolumePositivity
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.S.LocalFrameAxioms Formalism.MainNotions.LocalBesselAndTopKernel Formalism.QuantumDeterminants NumberField IsDedekindDomain ValuativeRel
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Finset
open scoped ComplexOrder

theorem Formalism.MainNotions.BridgeLemma.sum_split {α : Type} [DecidableEq α] (X : Finset α) (p : α → Prop) [DecidablePred p] (F : α → α → ℂ)
    (h1 : ∀ x y, p x → ¬ p y → F x y = 0) (h2 : ∀ x y, ¬ p x → p y → F x y = 0) :
    ∑ x ∈ X, ∑ y ∈ X, F x y =
      ∑ x ∈ X.filter p, ∑ y ∈ X.filter p, F x y + ∑ x ∈ X.filter (fun x => ¬ p x), ∑ y ∈ X.filter (fun x => ¬ p x), F x y := by sorry
