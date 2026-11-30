-- Prove2me | Theorems.hex_39.hex_dc.Thm_GroundTheory_Automorphic_Parabolic_isCompact_inf_integralGL
-- name    : GroundTheory.Automorphic.Parabolic.isCompact_inf_integralGL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:53:56.230023+00:00
-- url     : https://prove2.me/theorems/39dc5fe9-c382-42ba-8b13-283cf97b78bf
-- title:
--   Parabolic: is Compact inf integral GL
-- statement:
--   The Parabolic construction uses the is Compact inf integral GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaCellChar.lean#L461-L464
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaCellChar.lean#L461-L464

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set MeasureTheory Cartan
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {γ : Fin n → ℕ} {T : Fin n → Fin n → Prop} [DecidableRel T]
  (hT : ∀ i j, T i j → γ i < γ j) (hTt : ∀ i j k, T i j → T j k → T i k)
  {U : Subgroup (GL (Fin n) F)} (hU : IsPatternGroup (F := F) (T := T) U)
  (hUc : IsClosed (U : Set (GL (Fin n) F)))
include hT hTt hU hUc

theorem GroundTheory.Automorphic.Parabolic.isCompact_inf_integralGL : IsCompact ((U ⊓ integralGL F n : Subgroup (GL (Fin n) F)) :
    Set (GL (Fin n) F)) := by sorry
