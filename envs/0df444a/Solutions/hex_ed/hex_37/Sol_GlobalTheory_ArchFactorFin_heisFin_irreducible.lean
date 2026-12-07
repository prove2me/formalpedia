-- Prove2me | solution 1 for GlobalTheory.ArchFactorFin.heisFin_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:14:33.311549+00:00
-- url     : https://prove2.me/submissions/f26a2265-e0f9-48dd-8c5a-74797c5c5381

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_dd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DixmierCommutantScalar
import Definitions.hex_a0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisFin
import Definitions.hex_7d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergPreservesSchwartzBruhatStatement
import Definitions.hex_19.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankSchwartzBruhatLeAleph0Statement
import Definitions.hex_26.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterNontrivialAtFinitePlaceStatement
import Definitions.hex_3a.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergFiniteAdelicIrreducibleStatement
import Definitions.hex_73.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzInfinitePlaceApprox
import Theorems.hex_39.hex_9f.Thm_GlobalTheory_T_heisenberg_finite_adelic_irreducible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Filter Topology
open GlobalTheory.FinHeis
open scoped Classical Matrix
open GlobalTheory GlobalTheory.ArchFactorFin
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.ArchFactorFin
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (ψ : AddChar (AF F) ℂ), Continuous ψ → (∀ v : HeightOneSpectrum (𝓞 F), ∃ t : Fv F v, psiLoc ψ v t ≠ 1) → ∀ N : Submodule ℂ ((κ → Af F) → ℂ), N ≤ SB (κ → Af F) → (∀ (a b : κ → Af F), ∀ g ∈ N, heisFin F ψ a b g ∈ N) → N = ⊥ ∨ N = SB (κ → Af F) := GlobalTheory.T.heisenberg_finite_adelic_irreducible
end GlobalTheory.ArchFactorFin
