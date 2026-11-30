-- Prove2me | Theorems.hex_10.hex_8b.Thm_GlobalTheory_InertiaRestrict_restrict_eq_one
-- name    : GlobalTheory.InertiaRestrict.restrict_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:09:51.833879+00:00
-- url     : https://prove2.me/theorems/108b6810-388b-51a5-baff-d1dfad6483d7
-- title:
--   Inertia Restrict: restrict eq one
-- statement:
--   The Inertia Restrict construction uses the restrict eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertiaRestrictFiniteAbelianUnramifiedEqOne.lean#L8-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertiaRestrictFiniteAbelianUnramifiedEqOne.lean#L8-L63

import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_52.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaRestrictFiniteAbelianUnramifiedEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal Neutral.B1
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.InertiaRestrict

theorem GlobalTheory.InertiaRestrict.restrict_eq_one : ∀ {K : Type} [Field K] [NumberField K] {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (e : Ω ≃ₐ[K] AlgebraicClosure K) (L : IntermediateField K (AlgebraicClosure K)) (h : IsFiniteAbelian K L) (v : HeightOneSpectrum (𝓞 K)), IsUnramifiedIn K v L → ∀ (A : ValuationSubring Ω), Formalism.ConjugateSelfDual.IsPlaceOver A v → ∀ σ : Formalism.ConjugateSelfDual.G K Ω, σ ∈ ReciprocityTheory.Gal.Ine (F := K) A → haveI := h.isGalois; AlgEquiv.restrictNormalHom L ((e.symm.trans σ).trans e) = 1 := by sorry
