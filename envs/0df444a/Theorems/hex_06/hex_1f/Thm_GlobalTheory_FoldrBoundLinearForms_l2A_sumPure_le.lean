-- Prove2me | Theorems.hex_06.hex_1f.Thm_GlobalTheory_FoldrBoundLinearForms_l2A_sumPure_le
-- name    : GlobalTheory.FoldrBoundLinearForms.l2A_sumPure_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:41:54.461278+00:00
-- url     : https://prove2.me/theorems/061f51da-7a31-5733-a838-21f353b6316e
-- title:
--   Foldr Bound Linear Forms: l2 A sum Pure le
-- statement:
--   The Foldr Bound Linear Forms construction uses the l2 A sum Pure le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteL2ABoundWords.lean#L220-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteL2ABoundWords.lean#L220-L260

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_dc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryPartnerDiagStatement
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
import Definitions.hex_f7.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergWordL2Bound
import Definitions.hex_03.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteL2ABoundWords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
noncomputable section
open MeasureTheory
open GlobalTheory GlobalTheory.FoldrBoundLinearForms
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable [Invertible (2 : AdeleRing (𝓞 F) F)]
omit [Invertible (2 : AdeleRing (𝓞 F) F)]

theorem GlobalTheory.FoldrBoundLinearForms.l2A_sumPure_le {m : ℕ} (μ : @Measure (κ → FiniteAdeleRing (𝓞 F) F) (borel _))
    (g : Fin m → (κ → FiniteAdeleRing (𝓞 F) F) → ℂ) (hg : ∀ i, Continuous (g i))
    (f : Fin m → SchwartzMap (κ → mixedEmbedding.mixedSpace F) ℂ) :
    GlobalTheory.WeilL2Words.l2A F μ (GlobalTheory.ThetaSobolevBase.sumPure g f) ≤
      (m : ENNReal) * ∑ i, (∫⁻ x, ‖f i x‖ₑ ^ 2) * @lintegral _ (borel _) μ (fun y => ‖g i y‖ₑ ^ 2) := by sorry
