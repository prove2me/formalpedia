-- Prove2me | Theorems.hex_47.hex_c0.Thm_GroundTheory_Automorphic_GJGlobal_isCuspidal_conj
-- name    : GroundTheory.Automorphic.GJGlobal.isCuspidal_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:33:34.659025+00:00
-- url     : https://prove2.me/theorems/47c0d5ae-40de-5612-abc6-e73ec278c026
-- title:
--   GJGlobal: is Cuspidal conj
-- statement:
--   The GJGlobal construction uses the is Cuspidal conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalSingular.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalSingular.lean#L26-L31

import Mathlib
import Definitions.hex_83.hex_9b.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfold
import Definitions.hex_cf.hex_a2.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalMean
import Definitions.hex_d1.hex_c2.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalRank
import Definitions.hex_e3.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalMellin
import Definitions.hex_8a.hex_e5.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalSingular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField ComplexConjugate
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n

theorem GroundTheory.Automorphic.GJGlobal.isCuspidal_conj {ψ : AdelicGLn.AdelicGL K n → ℂ} (h : IsCuspidal ψ) :
    IsCuspidal (fun g => conj (ψ g)) := by sorry
