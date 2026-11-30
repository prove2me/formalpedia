-- Prove2me | Theorems.hex_2d.hex_79.Thm_GlobalTheory_ToricFactor_mem_span_of_vanish
-- name    : GlobalTheory.ToricFactor.mem_span_of_vanish
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:14:49.526837+00:00
-- url     : https://prove2.me/theorems/2d79376d-124d-5baa-8c4b-983e27b663db
-- title:
--   Toric Factor: mem span of vanish
-- statement:
--   The Toric Factor construction uses the mem span of vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PropEOfAdmissible.lean#L16-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PropEOfAdmissible.lean#L16-L66

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ToNatAddValMul
import Definitions.hex_40.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.ToricFactor
open MvPolynomial

theorem GlobalTheory.ToricFactor.mem_span_of_vanish {σ O O' : Type} [Finite σ] [CommRing O] [CommRing O'] [IsDomain O'] (f : O →+* O')
    (hf : Function.Injective f) (b : σ → MvPolynomial σ O) (S : σ → Finset O') (hS : ∀ i, (S i).Nonempty)
    (hb : ∀ i, map f (b i) = ∏ r ∈ S i, (X i - C r)) (h : MvPolynomial σ O)
    (hev : ∀ x : σ → O', (∀ i, x i ∈ S i) → eval₂ f x h = 0) : h ∈ Ideal.span (Set.range b) := by sorry
