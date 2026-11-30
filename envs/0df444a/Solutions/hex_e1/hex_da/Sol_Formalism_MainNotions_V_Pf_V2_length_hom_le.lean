-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.length_hom_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:50:43.185932+00:00
-- url     : https://prove2.me/submissions/e288dc38-faa5-428e-ba4f-a772a32627a6

import Mathlib
import Definitions.hex_34.hex_07.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_CardOfIsFiniteLength
import Theorems.hex_db.hex_de.Thm_Formalism_MainNotions_V_Pf_V2_length_le_of_exact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2
open IsLocalRing
variable {O : Type*} [CommRing O] [IsLocalRing O]
  {Q : Type*} [AddCommGroup Q] [Module O Q]
namespace Formalism.MainNotions.V.Pf.V2
theorem _root_.solution (hQ : Module.length O ((O ⧸ maximalIdeal O) →ₗ[O] Q) ≤ 1)
    {M : Type*} [AddCommGroup M] [Module O M] (h : IsFiniteLength O M) :
    Module.length O (M →ₗ[O] Q) ≤ Module.length O M := by
  induction h with
  | @of_subsingleton M _ _ _ =>
    have : Subsingleton (M →ₗ[O] Q) := ⟨fun f g => LinearMap.ext fun x => by
      rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    rw [Module.length_eq_zero (R := O) (M := M →ₗ[O] Q)]
    exact bot_le
  | @of_simple_quotient M _ _ N hs _ ih =>
    obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hs
    have hIm : I = maximalIdeal O := IsLocalRing.eq_maximalIdeal hI
    subst hIm
    have hex : Function.Exact (LinearMap.lcomp O Q N.mkQ) (LinearMap.lcomp O Q N.subtype) := by
      intro g
      constructor
      · intro hg
        refine ⟨N.liftQ g ?_, ?_⟩
        · intro x hx
          have := LinearMap.congr_fun hg ⟨x, hx⟩
          simpa using this
        · ext x
          simp
      · rintro ⟨k, rfl⟩
        ext x
        have : N.mkQ (x : M) = 0 := (Submodule.Quotient.mk_eq_zero N).mpr x.2
        show k (N.mkQ (x : M)) = 0
        rw [this, map_zero]
    have h1 := length_le_of_exact _ _ hex
    have h2 : Module.length O ((M ⧸ N) →ₗ[O] Q) ≤ 1 := by
      rw [(LinearEquiv.congrLeft Q O e).length_eq]
      exact hQ
    have h3 := Module.length_eq_add_of_exact N.subtype N.mkQ (Submodule.injective_subtype _)
        (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ N)
    rw [h3, Module.length_eq_one O (M ⧸ N), add_comm]
    exact h1.trans (add_le_add h2 ih)
end Formalism.MainNotions.V.Pf.V2
