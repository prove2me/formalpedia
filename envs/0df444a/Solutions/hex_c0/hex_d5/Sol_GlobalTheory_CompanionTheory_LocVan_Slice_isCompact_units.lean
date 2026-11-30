-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocVan.Slice.isCompact_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:45:11.652418+00:00
-- url     : https://prove2.me/submissions/558aea94-16e4-4e4d-9349-54c213227313

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_1e.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjCompactOfDiagonalNilradical
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan GlobalTheory.CompanionTheory.LocVan.Slice
namespace GlobalTheory.CompanionTheory.LocVan.Slice
theorem _root_.solution {n : ℕ} {B₁ B₂ : Set (Matrix (Fin n) (Fin n) ℂ)}
    (h₁ : IsCompact B₁) (h₂ : IsCompact B₂) :
    IsCompact {u : GL (Fin n) ℂ | u.val ∈ B₁ ∧ (u⁻¹ : GL (Fin n) ℂ).val ∈ B₂} := by
  have h := (Units.isClosedEmbedding_embedProduct
    (α := Matrix (Fin n) (Fin n) ℂ)).isCompact_preimage
      (h₁.prod (h₂.image MulOpposite.continuous_op))
  convert h using 1
  ext u
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h, ⟨_, h', rfl⟩⟩
  · rintro ⟨h, ⟨x, hx, e⟩⟩
    have e' : x = (u⁻¹ : GL (Fin n) ℂ).val := MulOpposite.op_injective e
    exact ⟨h, e' ▸ hx⟩
end GlobalTheory.CompanionTheory.LocVan.Slice
