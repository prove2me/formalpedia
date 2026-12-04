-- Prove2me | solution 1 for GlobalTheory.HolDict.BorelK.orth_of_not_cdom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:40:41.925482+00:00
-- url     : https://prove2.me/submissions/a7f2f760-5db7-4b98-a281-aca9daeb7a0d

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifiedDerivedActionIsLieActionStatement
import Definitions.hex_32.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalLowestKtypeKilledByCompactRoots
import Theorems.hex_df.hex_db.Thm_GlobalTheory_HolDict_BorelK_isWtOn_proj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.BorelK
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Mt n → (H →L[ℂ] H)}
namespace GlobalTheory.HolDict.BorelK
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) {Λ μ : Fin n → ℝ} {w : H}
    (hw : IsWtOn (Formalism.REAL.Kset ε) σ μ w) (hμ : ¬ CDom ε μ Λ) :
    ∀ x ∈ sSup {S | IsKTypeOf ε σ Λ S}, ⟪w, x⟫_ℂ = 0 := by
  have hle : sSup {S | IsKTypeOf ε σ Λ S} ≤ (ℂ ∙ w)ᗮ := by
    apply sSup_le
    intro S hS x hx
    obtain ⟨hfd, hst, -, -, hmax⟩ := hS
    haveI := hfd
    have hp := isWtOn_proj hσ S hst hw
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    by_cases h0 : S.starProjection w = 0
    · have h3 := S.starProjection_inner_eq_zero w x hx
      rwa [h0, sub_zero] at h3
    · exact absurd (hmax μ _ (by rw [Submodule.starProjection_apply]; exact Submodule.coe_mem _) h0 hp) hμ
  intro x hx
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hx)
end GlobalTheory.HolDict.BorelK
