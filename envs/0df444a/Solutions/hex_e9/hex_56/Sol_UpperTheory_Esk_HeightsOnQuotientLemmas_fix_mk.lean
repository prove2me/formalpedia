-- Prove2me | solution 1 for UpperTheory.Esk.HeightsOnQuotientLemmas.fix_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:31:16.46461+00:00
-- url     : https://prove2.me/submissions/0e4c9c5e-6571-4d89-906a-f8a73f460b8a

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_67.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HeightsOnQuotientProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HeightsOnQuotientLemmas
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.HeightsOnQuotientLemmas
theorem _root_.solution (t : Fin 2 → F) (g : GL (Fin 2) F) : Fix t (g : PG F) ↔ ∃ c : F, t ᵥ* g.val = c • t := by
  obtain ⟨ζ, hζ, e⟩ : ∃ ζ ∈ Subgroup.center (GL (Fin 2) F), (g : PG F).out = g * ζ := by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center (GL (Fin 2) F)) g
    exact ⟨h, h.2, hh⟩
  obtain ⟨h1, h2, h3⟩ := center_entries hζ
  have hl : ζ 0 0 ≠ 0 := by
    intro h0
    apply ζ.det_ne_zero
    rw [Matrix.det_fin_two, h1, ← h3, h0]
    ring
  have hv : ∀ u : Fin 2 → F, u ᵥ* (ζ : Matrix (Fin 2) (Fin 2) F) = ζ 0 0 • u := by
    intro u
    funext i
    fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, h1, h2, h3, mul_comm]
  unfold Fix
  rw [e, Units.val_mul, ← Matrix.vecMul_vecMul, hv]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨(ζ 0 0)⁻¹ * c, ?_⟩
    rw [mul_smul, ← hc, smul_smul, inv_mul_cancel₀ hl, one_smul]
  · rintro ⟨c, hc⟩
    exact ⟨ζ 0 0 * c, by rw [hc, smul_smul]⟩
end UpperTheory.Esk.HeightsOnQuotientLemmas
