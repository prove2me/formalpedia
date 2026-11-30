-- Prove2me | Theorems.hex_01.hex_50.Thm_GlobalTheory_FontaineFullyFaithful_uniq_of_span
-- name    : GlobalTheory.FontaineFullyFaithful.uniq_of_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:29:08.945491+00:00
-- url     : https://prove2.me/theorems/01509bb1-2dd3-5ef3-ad05-69a356164ecc
-- title:
--   Fontaine Fully Faithful: uniq of span
-- statement:
--   The Fontaine Fully Faithful construction uses the uniq of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachFunctorFullyFaithful.lean#L63-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachFunctorFullyFaithful.lean#L63-L74

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_74.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFunctorFullyFaithful
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.FontaineFullyFaithful

theorem GlobalTheory.FontaineFullyFaithful.uniq_of_span {O R M N ι : Type} [CommRing O] [CommRing R] [Algebra O R] [AddCommGroup M]
    [Module O M] [AddCommGroup N] [Module O N] (v : ι → R ⊗[O] M)
    (hv : Submodule.span R (Set.range v) = ⊤) (g g' : M →ₗ[O] N)
    (hinj : Function.Injective (fun n : N => (1 : R) ⊗ₜ[O] n))
    (h : ∀ i, TensorProduct.map (LinearMap.id : R →ₗ[O] R) g (v i) =
      TensorProduct.map (LinearMap.id : R →ₗ[O] R) g' (v i)) (m : M) : g m = g' m := by sorry
