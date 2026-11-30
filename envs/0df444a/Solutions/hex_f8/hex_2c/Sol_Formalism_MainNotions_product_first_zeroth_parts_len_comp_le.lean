-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.len_comp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:20:19.880402+00:00
-- url     : https://prove2.me/submissions/696a2b39-29ba-43ce-b1f9-75f2bcebdc38

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}
variable (D u)
variable {D u}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (A : Submodule R M) (g h : M →ₗ[R] M)
    (hg : A.map g ≤ A) (_hh : A.map h ≤ A) :
    Module.length R (A ⧸ (A.map (g ∘ₗ h)).comap A.subtype) ≤
      Module.length R (A ⧸ (A.map g).comap A.subtype) + Module.length R (A ⧸ (A.map h).comap A.subtype) := by
  have hg' : ∀ x ∈ A, g x ∈ A := fun x hx => hg ⟨x, hx, rfl⟩
  let γ : A →ₗ[R] A := g.restrict hg'
  have hHQ : (A.map h).comap A.subtype ≤ ((A.map (g ∘ₗ h)).comap A.subtype).comap γ := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := hx
    exact ⟨a, ha, by
      show g (h a) = g (x : M)
      rw [hax]; rfl⟩
  let γb : (A ⧸ (A.map h).comap A.subtype) →ₗ[R] (A ⧸ (A.map (g ∘ₗ h)).comap A.subtype) :=
    Submodule.mapQ _ _ γ hHQ
  have e := Module.length_eq_add_of_exact (LinearMap.range γb).subtype (LinearMap.range γb).mkQ
    (Submodule.subtype_injective _) (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  have h1 : Module.length R (LinearMap.range γb) ≤ Module.length R (A ⧸ (A.map h).comap A.subtype) :=
    Module.length_le_of_surjective γb.rangeRestrict γb.surjective_rangeRestrict
  have hP : (A.map g).comap A.subtype ≤
      LinearMap.ker ((LinearMap.range γb).mkQ ∘ₗ ((A.map (g ∘ₗ h)).comap A.subtype).mkQ) := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    refine ⟨Submodule.Quotient.mk ⟨a, ha⟩, ?_⟩
    show Submodule.Quotient.mk (γ ⟨a, ha⟩) = Submodule.Quotient.mk x
    congr 1
    exact Subtype.ext hax
  have hs : Function.Surjective (Submodule.liftQ _ _ hP) := by
    rw [← LinearMap.range_eq_top, Submodule.range_liftQ, LinearMap.range_eq_top]
    exact (Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)
  have h2 := Module.length_le_of_surjective _ hs
  rw [e, add_comm]
  exact add_le_add h2 h1
end Formalism.MainNotions.product_first_zeroth_parts
