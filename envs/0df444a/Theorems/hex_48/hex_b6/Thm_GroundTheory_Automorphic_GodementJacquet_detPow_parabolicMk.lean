-- Prove2me | Theorems.hex_48.hex_b6.Thm_GroundTheory_Automorphic_GodementJacquet_detPow_parabolicMk
-- name    : GroundTheory.Automorphic.GodementJacquet.detPow_parabolicMk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:06:13.05816+00:00
-- url     : https://prove2.me/theorems/48b69bc0-cf67-525e-9ef4-91a9ab260e49
-- title:
--   Godement Jacquet: det Pow parabolic Mk
-- statement:
--   The Godement Jacquet construction uses the det Pow parabolic Mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJInducedZeta.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJInducedZeta.lean#L77-L80

import Mathlib
import Definitions.hex_35.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJParabolicFubini
import Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta
import Definitions.hex_9f.hex_93.Def_GroundTheory_AutomorphicForms_HaarCosets
import Definitions.hex_9f.hex_9f.Def_GroundTheory_AutomorphicForms_GL2_GJInducedZeta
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
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory Polynomial ValuativeRel Topology
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {α : Type*} [LinearOrder α] {β : Fin n → α}

theorem GroundTheory.Automorphic.GodementJacquet.detPow_parabolicMk (m : levi F n β) (u : UnipotentIndex n β → F) (s : ℂ) :
    detPow ((parabolicMk β m u : blockUpper F n β) : GL (Fin n) F) s =
      detPow (m : GL (Fin n) F) s := by sorry
