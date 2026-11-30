-- Prove2me | Theorems.hex_18.hex_5f.Thm_GroundTheory_Automorphic_MultiplicityOne_eq_zero_of_whittaker_eq_zero
-- name    : GroundTheory.Automorphic.MultiplicityOne.eq_zero_of_whittaker_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T23:10:15.724863+00:00
-- url     : https://prove2.me/theorems/185fbf34-e939-57a9-9a48-f63520163025
-- title:
--   Multiplicity One: eq zero of whittaker eq zero
-- statement:
--   The Multiplicity One construction uses the eq zero of whittaker eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Injective.lean#L77-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Injective.lean#L77-L100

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

theorem GroundTheory.Automorphic.MultiplicityOne.eq_zero_of_whittaker_eq_zero {ϕ : AdelicGLn.AdelicGL K n → ℂ} (hc : Continuous ϕ)
    (hl : IsLeftInvariant ϕ) (hcusp : IsCuspidal ϕ)
    (hV : ∃ V : OpenSubgroup (AdelicGLn.FiniteAdelicGL K n),
      ∀ g, ∀ v ∈ V, ϕ (g * finEmb K n v) = ϕ g)
    (hW : ∀ g, whittaker ϕ g = 0) : ϕ = 0 := by sorry
