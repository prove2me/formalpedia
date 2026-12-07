-- Prove2me | Theorems.hex_28.hex_08.Thm_GlobalTheory_ConeFinVanish_eventually_schr_pureA
-- name    : GlobalTheory.ConeFinVanish.eventually_schr_pureA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:35:01.126758+00:00
-- url     : https://prove2.me/theorems/28088c22-cf9e-5663-8cf4-5af62a030b5f
-- title:
--   Cone Fin Vanish: eventually schr pure A
-- statement:
--   The Cone Fin Vanish construction uses the eventually schr pure A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeASchwartzTripleIdentity.lean#L66-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeASchwartzTripleIdentity.lean#L66-L95

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_95.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermitianOfSkew
import Definitions.hex_ea.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceCharacterAnnihilatorCompact
import Definitions.hex_fb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPrimeAdditiveCharacterUnramified
import Definitions.hex_59.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNatMulIntegralMatricesSubsetOpenAddSubgrou
import Definitions.hex_4a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeASchwartzTripleIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeFinVanish
open scoped nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ConeFinVanish.eventually_schr_pureA {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ} (hψ : Continuous ψ)
    {g : (κ → Af F) → ℂ} (hg : g ∈ SB (κ → Af F)) (w : (κ → AF F) × (κ → AF F)) :
    ∀ᶠ α in 𝓝 (0 : Af F), ∀ f : (κ → mixedEmbedding.mixedSpace F) → ℂ,
      schr ψ (pairA F 0 α • w) (pureA F f g) = pureA F f g := by sorry
