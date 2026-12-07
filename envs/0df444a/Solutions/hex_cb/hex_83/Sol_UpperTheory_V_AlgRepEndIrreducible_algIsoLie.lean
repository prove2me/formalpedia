-- Prove2me | solution 1 for UpperTheory.V.AlgRepEndIrreducible.algIsoLie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:17:42.049205+00:00
-- url     : https://prove2.me/submissions/5a914fb9-e646-449f-87e8-b3ed52d2cf63

import Definitions.hex_53.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_AlgIrr
import Definitions.hex_62.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_MultiHW
import Definitions.hex_52.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_WtEq
import Definitions.hex_fa.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_HwIso
import Definitions.hex_5d.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_IsAlgIsoRefl
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
import Definitions.hex_c8.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_AlgIsoLie
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_30.hex_32.Thm_Formalism_REAL_qDetHW
import Theorems.hex_ab.hex_cb.Thm_GlobalTheory_CuspRep_map_qdet
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b5.hex_93.Thm_UpperTheory_V_AlgRepEndIrreducible_algIrr
import Theorems.hex_8e.hex_26.Thm_UpperTheory_V_AlgRepEndIrreducible_hwIso
import Theorems.hex_da.hex_d8.Thm_UpperTheory_V_AlgRepEndIrreducible_multiHW
import Theorems.hex_ec.hex_0a.Thm_UpperTheory_V_AlgRepEndIrreducible_wtEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.AlgRepEndIrreducible
open scoped TensorProduct
private theorem hw_prod {E : Type} [Field E] [NumberField E] {a : ℕ} (Ξ : AlgRep E a) (τ : E →+* ℂ) (m : Multiset ℂ)
    (h : UpperTheory.V.Af.AlgInfChar Ξ τ m) (hgl : Formalism.REAL.GlRel (eEnd Ξ τ)) (ν : Fin a → ℂ) (v : Fin Ξ.d → ℂ)
    (hv : v ≠ 0) (hw : Formalism.REAL.IsHW (eEnd Ξ τ) ν v) (u : ℂ) :
    ∏ k : Fin a, (u - (k : ℂ) + ν k) = (m.map (u - ((a : ℂ) - 1) / 2 + ·)).prod := by
  let f := (Matrix.toLinAlgEquiv' : Matrix (Fin Ξ.d) (Fin Ξ.d) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin Ξ.d → ℂ)).toAlgHom
  have hf : ∀ M v, f M v = M *ᵥ v := fun _ _ => rfl
  have h1 := Formalism.REAL.qDetHW _ a (fun i j => f (eL Ξ.dmat τ i j)) ν v hgl hw u
  have h2 : Formalism.REAL.qdet (eL Ξ.dmat τ) u =
      (m.map (u - ((a : ℂ) - 1) / 2 + ·)).prod • (1 : Matrix (Fin Ξ.d) (Fin Ξ.d) ℂ) := by
    have h3 := h.2 (u - ((a : ℂ) - 1) / 2)
    rw [sub_add_cancel] at h3
    exact h3
  rw [← map_qdet, h2, hf, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  exact (smul_left_injective ℂ hv h1).symm
end

set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.AlgRepEndIrreducible
open scoped TensorProduct
namespace UpperTheory.V.AlgRepEndIrreducible
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (Ξ Ξ' : AlgRep E a) (m : (E →+* ℂ) → Multiset ℂ),
      (∀ τ, UpperTheory.V.Af.AlgInfChar Ξ τ (m τ)) → (∀ τ, UpperTheory.V.Af.AlgInfChar Ξ' τ (m τ)) →
      ∃ T : (Fin Ξ.d → ℂ) ≃ₗ[ℂ] (Fin Ξ'.d → ℂ), ∀ τ i j v, T (eEnd Ξ τ i j v) = eEnd Ξ' τ i j (T v) := by
  intro E _ _ _ a Ξ Ξ' m h h'
  haveI : Nonempty (Fin Ξ.d) := ⟨⟨0, Ξ.pos⟩⟩
  haveI : Nonempty (Fin Ξ'.d) := ⟨⟨0, Ξ'.pos⟩⟩
  obtain ⟨hM, hS⟩ := algIrr E a Ξ
  obtain ⟨hM', hS'⟩ := algIrr E a Ξ'
  obtain ⟨ν, v, hv, hν⟩ := multiHW _ _ a (eEnd Ξ) hM
  obtain ⟨ν', v', hv', hν'⟩ := multiHW _ _ a (eEnd Ξ') hM'
  obtain rfl : ν = ν' := funext fun τ => wtEq a _ _ (hν τ).2 (hν' τ).2 fun u =>
    (hw_prod Ξ τ _ (h τ) (hM.1 τ) _ v hv (hν τ).1 u).trans
      (hw_prod Ξ' τ _ (h' τ) (hM'.1 τ) _ v' hv' (hν' τ).1 u).symm
  exact hwIso _ _ a (eEnd Ξ) _ (eEnd Ξ') hM hM' hS hS' ν v v' hv hv' (fun τ => (hν τ).1) (fun τ => (hν' τ).1)
end UpperTheory.V.AlgRepEndIrreducible
