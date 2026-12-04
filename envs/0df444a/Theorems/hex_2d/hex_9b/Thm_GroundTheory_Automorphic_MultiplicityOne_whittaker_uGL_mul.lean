-- Prove2me | Theorems.hex_2d.hex_9b.Thm_GroundTheory_Automorphic_MultiplicityOne_whittaker_uGL_mul
-- name    : GroundTheory.Automorphic.MultiplicityOne.whittaker_uGL_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:09:11.254403+00:00
-- url     : https://prove2.me/theorems/2d9b6e53-9382-5ab2-9d81-638b263a35e8
-- title:
--   Multiplicity One: whittaker u GL mul
-- statement:
--   The Multiplicity One construction uses the whittaker u GL mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Equivariance.lean#L148-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Equivariance.lean#L148-L196

import Mathlib
import Definitions.hex_a2.hex_d4.Def_GroundTheory_AutomorphicForms_MultiplicityOne_NormOne
import Definitions.hex_31.hex_4c.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Equivariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
open AutomorphicForm FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.MultiplicityOne.whittaker_uGL_mul {ϕ : AdelicGLn.AdelicGL K n → ℂ} (hc : Continuous ϕ)
    (hl : IsLeftInvariant ϕ) (X : Pos n → 𝔸[K]) (g : AdelicGLn.AdelicGL K n) :
    whittaker ϕ (uGL X * g) = (GroundTheory.Global.adelicChar K (supSum 0 X) : ℂ) * whittaker ϕ g := by sorry
