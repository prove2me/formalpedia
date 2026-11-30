-- Prove2me | Theorems.hex_22.hex_e0.Thm_GlobalTheory_CuspRep_RankOne_scalar_of_finite
-- name    : GlobalTheory.CuspRep.RankOne.scalar_of_finite
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:16:43.218017+00:00
-- url     : https://prove2.me/theorems/22e0cdf3-4083-5333-ae09-050ed38c8abc
-- title:
--   Rank One: scalar of finite
-- statement:
--   The Rank One construction uses the scalar of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinGLMemOfPow.lean#L69-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinGLMemOfPow.lean#L69-L92

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_01.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinGLMemOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.RankOne
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.CuspRep.RankOne.scalar_of_finite {a : ℕ} (π : CuspSub E a) (T : Module.End ℂ (Sm E a)) (hT : ∀ o, Commute T (act o))
    (hV : ∀ ψ ∈ π.V, T ψ ∈ π.V) {φ : Sm E a} (hφ : φ ∈ π.V) (h0 : φ ≠ 0) (S : Submodule ℂ (Sm E a))
    [FiniteDimensional ℂ S] (hS : ∀ i : ℕ, (T ^ i) φ ∈ S) : ∃ c : ℂ, ∀ ψ ∈ π.V, T ψ = c • ψ := by sorry
