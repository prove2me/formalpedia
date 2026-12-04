-- Prove2me | Theorems.hex_04.hex_10.Thm_GlobalTheory_AutMult_Model_not_isIrrUnitary_two
-- name    : GlobalTheory.AutMult.Model.not_isIrrUnitary_two
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:58:22.022019+00:00
-- url     : https://prove2.me/theorems/0410f63f-cff5-5550-a4a2-f89c942ea750
-- title:
--   Model: not is Irr Unitary two
-- statement:
--   The Model construction uses the not is Irr Unitary two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MemL2AutomorphicCharacter.lean#L233-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MemL2AutomorphicCharacter.lean#L233-L238

import Mathlib
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstantOneNotCuspidalOfIsotropic
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2AutomorphicCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta MeasureTheory NumberField Filter GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AdelicU GlobalTheory.Cusp
open GlobalTheory.Mem.Th GlobalTheory.Cusp.Model GlobalTheory.CuspDecay.Model
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.AutMult GlobalTheory.AutMult.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {χ : GA D V →* Circle}

theorem GlobalTheory.AutMult.Model.not_isIrrUnitary_two {G : Type} [Group G] [TopologicalSpace G] :
    ¬ IsIrrUnitary (1 : G →* (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) := by sorry
