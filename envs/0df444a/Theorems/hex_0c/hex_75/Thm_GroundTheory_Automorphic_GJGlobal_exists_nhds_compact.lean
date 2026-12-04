-- Prove2me | Theorems.hex_0c.hex_75.Thm_GroundTheory_Automorphic_GJGlobal_exists_nhds_compact
-- name    : GroundTheory.Automorphic.GJGlobal.exists_nhds_compact
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:27:00.81154+00:00
-- url     : https://prove2.me/theorems/0c7586b0-f086-5951-b001-3cc9879e42a1
-- title:
--   GJGlobal: exists nhds compact
-- statement:
--   The GJGlobal construction uses the exists nhds compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeCont.lean#L110-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeCont.lean#L110-L127

import Mathlib
import Definitions.hex_5a.hex_3a.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeBounds
import Definitions.hex_4f.hex_a5.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.exists_nhds_compact (p₀ : {r : ℝ // 0 < r} × AdelicGLn.AdelicGL K n ×
    AdelicGLn.AdelicGL K n) :
    ∃ A B : Set (AdelicGLn.AdelicGL K n), IsCompact A ∧ IsCompact B ∧
      {p : {r : ℝ // 0 < r} × AdelicGLn.AdelicGL K n × AdelicGLn.AdelicGL K n |
        (p₀.1 : ℝ) / 2 < p.1 ∧ p.2.1 ∈ A ∧ p.2.2 ∈ B} ∈ 𝓝 p₀ := by sorry
