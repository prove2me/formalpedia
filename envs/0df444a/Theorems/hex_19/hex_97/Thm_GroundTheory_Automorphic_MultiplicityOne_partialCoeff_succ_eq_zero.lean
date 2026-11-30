-- Prove2me | Theorems.hex_19.hex_97.Thm_GroundTheory_Automorphic_MultiplicityOne_partialCoeff_succ_eq_zero
-- name    : GroundTheory.Automorphic.MultiplicityOne.partialCoeff_succ_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T23:10:15.787132+00:00
-- url     : https://prove2.me/theorems/19974897-376a-5b9a-bd7d-c96a5637707e
-- title:
--   Multiplicity One: partial Coeff succ eq zero
-- statement:
--   The Multiplicity One construction uses the partial Coeff succ eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Injective.lean#L17-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Injective.lean#L17-L75

import Mathlib
import Definitions.hex_c6.hex_18.Def_GroundTheory_AutomorphicForms_FourierWhittaker
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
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

theorem GroundTheory.Automorphic.MultiplicityOne.partialCoeff_succ_eq_zero {ϕ : AdelicGLn.AdelicGL K n → ℂ} (hc : Continuous ϕ)
    (hl : IsLeftInvariant ϕ) (hcusp : IsCuspidal ϕ) {V : OpenSubgroup (AdelicGLn.FiniteAdelicGL K n)}
    (hV : ∀ g, ∀ v ∈ V, ϕ (g * finEmb K n v) = ϕ g) {k : ℕ} (hk0 : 0 < k) (hk : k < n)
    (h0 : ∀ g, partialCoeff ϕ k g = 0) (g : AdelicGLn.AdelicGL K n) :
    partialCoeff ϕ (k + 1) g = 0 := by sorry
