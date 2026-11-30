-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.annihilation_of_scaled_spans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:57:38.35076+00:00
-- url     : https://prove2.me/submissions/8e299f67-8d66-4dac-b1be-7fb8491b2e32

import Definitions.hex_97.hex_91.Def_Formalism_SharpRestriction_LevelLetterCocycles_LamPS
import Definitions.hex_c4.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_MixedPositionHypothesis
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_f3.hex_de.Thm_Formalism_ZetaNonvanishing_EisensteinCokernelLengthsFacts_FactorialValuationBoundsFacts_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution {O M ι : Type} [CommRing O] [AddCommGroup M] [Module O M] [Fintype ι] [DecidableEq M]
    (J : ι → Submodule O M) (B Im : Submodule O M) (s : ι → Finset M) (hB : B ≤ Im) (a b : ℕ) (p : M)
    (hp : a • p ∈ (⨆ c, J c) ⊔ B) (hU : ∀ c, ∀ x ∈ J c, b • x ∈ Im ⊔ Submodule.span O (s c : Set M)) :
    b • a • p ∈ Submodule.span O ((Finset.univ.biUnion s : Finset M) : Set M) ⊔ Im := by
  classical
  have key : (⨆ c, J c) ≤
      (Submodule.span O ((Finset.univ.biUnion s : Finset M) : Set M) ⊔ Im).comap
        (b • LinearMap.id : M →ₗ[O] M) := by
    refine iSup_le fun c y hy => ?_
    have h1 := hU c y hy
    have hle : Im ⊔ Submodule.span O (s c : Set M) ≤
        Submodule.span O ((Finset.univ.biUnion s : Finset M) : Set M) ⊔ Im := by
      refine sup_le le_sup_right (le_sup_of_le_left (Submodule.span_mono ?_))
      intro z hz
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, Finset.mem_coe.1 hz⟩)
    show b • y ∈ (Submodule.span O ((Finset.univ.biUnion s : Finset M) : Set M) ⊔ Im)
    exact hle h1
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 hp
  rw [← hxy, smul_add]
  have hx' : b • x ∈ Submodule.span O ((Finset.univ.biUnion s : Finset M) : Set M) ⊔ Im := key hx
  exact Submodule.add_mem _ hx' (Submodule.mem_sup_right (nsmul_mem (hB hy) b))
end Formalism.MainNotions.N.Ln34
