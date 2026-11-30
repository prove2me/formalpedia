-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.latIn_isLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:16:27.738947+00:00
-- url     : https://prove2.me/submissions/06adbe22-0a35-49c7-b57e-934cb19bf380

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_b3.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FgInfRestrictScalarsOfIntegers
import Definitions.hex_7d.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsTotallyRealEvenNegPlacesLocalNorm
import Theorems.hex_b0.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_HT_exists_smul_mem_of_mem_span_val
import Theorems.hex_6d.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_HT_fg_inf_restrictScalars_of_integers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
open Module NumberField
namespace GlobalTheory.CompanionTheory.Ar.HT
theorem _root_.solution : ∀ (C : Type) [Field C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] (hv : v.Integers O) (V : Type) [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V] (L : Submodule O V) (U : Submodule C V), L.FG → U ≤ Submodule.span C (L : Set V) → (latIn L U).IsLattice C := by
  intro C _ v O _ _ hv V _ _ _ _ L U hL hU
  have hfg := GlobalTheory.CompanionTheory.Ar.HT.fg_inf_restrictScalars_of_integers C v O hv V L U hL
  refine ⟨?_, ?_⟩
  · have hinj : Function.Injective (U.subtype.restrictScalars O) := Subtype.val_injective
    apply Submodule.fg_of_fg_map_injective (U.subtype.restrictScalars O) hinj
    convert hfg using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h2⟩, h1, rfl⟩
  · rw [eq_top_iff]
    intro u _
    obtain ⟨c, hc, hcu⟩ := exists_smul_mem_of_mem_span_val hv L (hU u.2)
    have h1 : c • u ∈ Submodule.span C (latIn L U : Set U) := Submodule.subset_span hcu
    have h2 := Submodule.smul_mem _ c⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2
end GlobalTheory.CompanionTheory.Ar.HT
