-- Prove2me | Theorems.hex_11.hex_88.Thm_GroundTheory_Automorphic_Adele2_vecMul_mem_unitBall2_iff
-- name    : GroundTheory.Automorphic.Adele2.vecMul_mem_unitBall2_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:42:24.388444+00:00
-- url     : https://prove2.me/theorems/11880116-f638-5c42-a882-87662680c681
-- title:
--   Adele2: vec Mul mem unit Ball2 iff
-- statement:
--   The Adele2 construction uses the vec Mul mem unit Ball2 iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/IdeleModuleDetOfMemMaxCompact.lean#L160-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/IdeleModuleDetOfMemMaxCompact.lean#L160-L171

import Mathlib
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
open NumberField IsDedekindDomain MeasureTheory Measure Matrix GroundTheory.Global
  GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing ENNReal
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}

theorem GroundTheory.Automorphic.Adele2.vecMul_mem_unitBall2_iff {k : GL (Fin 2) 𝔸[K]}
    (hk : k ∈ (maxCompact : Subgroup (AdelicGLn.AdelicGL K 2))) (x : Fin 2 → 𝔸[K]) :
    x ᵥ* (k : Matrix (Fin 2) (Fin 2) 𝔸[K]) ∈ unitBall2 ↔ x ∈ unitBall2 := by sorry
