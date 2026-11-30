-- Prove2me | solution 1 for Formalism.ExponentWindows.G.BR.exists_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:48:46.316982+00:00
-- url     : https://prove2.me/submissions/6f879267-6417-47e9-97ce-ed522bd1565f

import Mathlib
import Definitions.hex_68.hex_8b.Def_Formalism_DistinguishedUnitIdeals_BridgeLevelOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Theorems.hex_76.hex_ca.Thm_Formalism_ExponentWindows_G_BR_alg_ne
import Theorems.hex_91.hex_ec.Thm_Formalism_ExponentWindows_G_BR_den_D

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices PT
open Formalism.ExponentWindows.G.BR
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
  {LL : Type} [Field LL] [Algebra O LL] [IsFractionRing O LL] {D : Type} [AddCommGroup D]
  [Module LL D] {r : ℕ}
namespace Formalism.ExponentWindows.G.BR
theorem _root_.solution (hϖ : Irreducible ϖ) (lam : Fin r → D) (hI : LinearIndependent LL lam)
    (hS : Submodule.span LL (Set.range lam) = ⊤) (W : Submodule LL D)
    (U : Submodule O (Fin r → O))
    (hU : ∀ v : Fin r → O, v ∈ U ↔ ∑ k, algebraMap O LL (v k) • lam k ∈ W)
    (g : (Fin r → O) →ₗ[O] (Fin r → O)) (hg : ∀ v ∈ U, g v = 0) (l : Fin r) :
    ∃ f : D →ₗ[LL] LL, (∀ k, f (lam k) = algebraMap O LL (g (sv O k) l)) ∧ ∀ w ∈ W, f w = 0 := by
  let bD : Module.Basis (Fin r) LL D := Module.Basis.mk hI hS.ge
  let f : D →ₗ[LL] LL := bD.constr LL fun k => algebraMap O LL (g (sv O k) l)
  have hf : ∀ k, f (lam k) = algebraMap O LL (g (sv O k) l) := by
    intro k
    have h1 : bD k = lam k := Module.Basis.mk_apply hI hS.ge k
    rw [← h1]
    exact bD.constr_basis LL _ k
  refine ⟨f, hf, fun w hw => ?_⟩
  obtain ⟨N, o, ho⟩ := den_D (LL := LL) hϖ lam hS w
  have h1 : o ∈ U := by
    rw [hU, ← ho]
    exact W.smul_mem _ hw
  have h2 : f (algebraMap O LL (ϖ ^ N) • w) = algebraMap O LL (g o l) := by
    rw [ho, map_sum, LinearMap.pi_apply_eq_sum_univ g o, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hf, smul_eq_mul, Pi.smul_apply, smul_eq_mul, map_mul]
    rfl
  rw [hg o h1, Pi.zero_apply, map_zero, map_smul, smul_eq_mul] at h2
  exact (mul_eq_zero.1 h2).resolve_left (alg_ne (LL := LL) hϖ N)
end Formalism.ExponentWindows.G.BR
