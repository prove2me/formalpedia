-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_card_zBasis_eq_mul_finrank_352092b2a9be
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:40:40.190715+00:00
-- url     : https://prove2.me/submissions/43dd6c3a-1a8d-44d4-990d-ae13896cd1fe

import Mathlib
import Definitions.hex_bf.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_Covolume
import Definitions.hex_f9.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_GramLieEqConjTransposeMul
import Definitions.hex_7f.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CardZBasisEqMulFinrank
import Theorems.hex_2f.hex_24.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_mem_span_towerZBasis_463961db719f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField NumberField.ComplexEmbedding GroundTheory.Heights₂.Heights.LowerBoundFree
  Module Matrix
open scoped Matrix ComplexConjugate Kronecker
variable {Em : Type} [Field Em] [NumberField Em]
namespace GroundTheory.Heights₂.Heights.NineStatements
theorem _root_.solution {N : ℕ} {I : Submodule (𝓞 Em) (Fin N → Em)} {ρ : ℕ} {v : Fin ρ → Fin N → Em}
    (hv : IsNzFamily I ρ v) {m : ℕ} {b : Fin m → Fin N → Em} (hb : IsZBasis I b) :
    m = ρ * finrank ℚ Em := by
  obtain ⟨-, hvI, hli, hidx⟩ := hv
  set J := Submodule.span (𝓞 Em) (Set.range v)
  set t : Fin ρ × (Em →+* ℂ) → Fin N → Em := fun p => (towerZBasis hli p : Fin N → Em)
  have hJI : J ≤ I := Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact hvI a)
  have htZ : LinearIndependent ℤ t :=
    (towerZBasis hli).linearIndependent.map' J.subtype.toAddMonoidHom.toIntLinearMap
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have htQ : LinearIndependent ℚ t := (LinearIndependent.iff_fractionRing ℤ ℚ).1 htZ
  have hbQ : LinearIndependent ℚ b := (LinearIndependent.iff_fractionRing ℤ ℚ).1 hb.1
  have hIQ : ∀ x ∈ I, x ∈ Submodule.span ℚ (Set.range b) := fun x hx =>
    Submodule.span_le_restrictScalars ℤ ℚ _ ((hb.2 x).1 hx)
  have hspan : Submodule.span ℚ (Set.range t) = Submodule.span ℚ (Set.range b) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact hIQ _ (hJI (towerZBasis hli p).2)
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      have hbk : b k ∈ I := (hb.2 (b k)).2 (Submodule.subset_span ⟨k, rfl⟩)
      have hmem : J.toAddSubgroup.relIndex I.toAddSubgroup • b k ∈ J :=
        AddSubgroup.nsmul_relIndex_mem J.toAddSubgroup (K := I.toAddSubgroup) hbk
      have hmemQ : J.toAddSubgroup.relIndex I.toAddSubgroup • b k ∈ Submodule.span ℚ (Set.range t) :=
        Submodule.span_le_restrictScalars ℤ ℚ _ (mem_span_towerZBasis hli hmem)
      have hk : b k = ((J.toAddSubgroup.relIndex I.toAddSubgroup : ℚ))⁻¹ •
          (J.toAddSubgroup.relIndex I.toAddSubgroup • b k) := by
        rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hidx), one_smul]
      rw [hk]
      exact Submodule.smul_mem _ _ hmemQ
  have h1 := finrank_span_eq_card htQ
  have h2 := finrank_span_eq_card hbQ
  rw [hspan, h2] at h1
  rw [Fintype.card_fin] at h1
  rw [h1, Fintype.card_prod, Fintype.card_fin, NumberField.Embeddings.card]
end GroundTheory.Heights₂.Heights.NineStatements
