-- Prove2me | solution 1 for GlobalTheory.FontaineFullyFaithful.exists_fixed_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:04:41.723042+00:00
-- url     : https://prove2.me/submissions/ea75d6f6-c957-463b-9cc0-1b89ee2dd603

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_74.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFunctorFullyFaithful
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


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
namespace GlobalTheory.FontaineFullyFaithful
theorem _root_.solution {O R M N : Type} [CommRing O] [CommRing R] [Algebra O R] [AddCommGroup M]
    [Module O M] [AddCommGroup N] [Module O N] (g : M →ₗ[O] R ⊗[O] N)
    (hinj : Function.Injective (fun n : N => (1 : R) ⊗ₜ[O] n)) (hg : ∀ m, ∃ n, g m = (1 : R) ⊗ₜ[O] n) :
    ∃ F0 : M →ₗ[O] N, ∀ m, (1 : R) ⊗ₜ[O] F0 m = g m := by
  let ι : N →ₗ[O] R ⊗[O] N := TensorProduct.mk O R N 1
  have hι : Function.Injective ι := hinj
  have hg' : ∀ m, g m ∈ LinearMap.range ι := fun m => by
    obtain ⟨n, hn⟩ := hg m; exact ⟨n, hn.symm⟩
  refine ⟨(LinearEquiv.ofInjective ι hι).symm.toLinearMap.comp (g.codRestrict _ hg'), fun m => ?_⟩
  exact LinearEquiv.ofInjective_symm_apply (h := hι) ι (g.codRestrict _ hg' m)
end GlobalTheory.FontaineFullyFaithful
