-- Prove2me | Theorems.hex_19.hex_dc.Thm_GroundTheory_Automorphic_Parabolic_mem_integralGL_iff_patCoord
-- name    : GroundTheory.Automorphic.Parabolic.mem_integralGL_iff_patCoord
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:20:04.745061+00:00
-- url     : https://prove2.me/theorems/19dc78d1-aa23-4458-a282-bd980fa3f8f2
-- title:
--   Parabolic: mem integral GL iff pat Coord
-- statement:
--   The Parabolic construction uses the mem integral GL iff pat Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaCellChar.lean#L131-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaCellChar.lean#L131-L145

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
variable (γ : Fin n → ℕ) (T : Fin n → Fin n → Prop) [DecidableRel T]
variable {γ T}
variable (hT : ∀ i j, T i j → γ i < γ j)
include hT
variable {U : Subgroup (GL (Fin n) F)} (hU : IsPatternGroup (F := F) (T := T) U)
include hU

theorem GroundTheory.Automorphic.Parabolic.mem_integralGL_iff_patCoord {g : GL (Fin n) F} (hg : g ∈ U) :
    g ∈ integralGL F n ↔ ∀ p : PatIdx T, patCoord T g p ∈ 𝒪[F] := by sorry
