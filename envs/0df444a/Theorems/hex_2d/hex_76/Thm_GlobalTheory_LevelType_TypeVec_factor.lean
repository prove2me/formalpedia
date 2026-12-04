-- Prove2me | Theorems.hex_2d.hex_76.Thm_GlobalTheory_LevelType_TypeVec_factor
-- name    : GlobalTheory.LevelType.TypeVec.factor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:38:07.162485+00:00
-- url     : https://prove2.me/theorems/2d76014b-387d-5bd6-a67c-807a871dc261
-- title:
--   Type Vec: factor
-- statement:
--   The Type Vec construction uses the factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsLiftOfMemKO.lean#L357-L461
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsLiftOfMemKO.lean#L357-L461

import Mathlib
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_30.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContractNeZero
import Definitions.hex_e3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsLiftOfMemKO
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelType
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.SmGL.DepthZero ValuativeRel Matrix
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {p : ℕ}
  {n : Type} [Fintype n] [DecidableEq n]
variable [Fact p.Prime]

theorem GlobalTheory.LevelType.TypeVec.factor {α : Type} [Fintype α] [DecidableEq α] {m : α → Type} [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
    {X : α → Type} [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)] (ρ : ∀ a, Representation ℂ (GL (m a) F) (X a)) (a : α)
    {z : MonoidAlgebra ℂ (GL (m a) (ZMod p))} {y : PiTensorProduct ℂ X}
    (hy : TypeVec ((piTensor ρ).comp (MonoidHom.mulSingle (fun j => GL (m j) F) a)) z y) : ∃ x, TypeVec (ρ a) z x := by sorry
