-- Prove2me | solution 1 for UpperTheory.Esk.EllipticFixedPointTerms.supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:29:47.228776+00:00
-- url     : https://prove2.me/submissions/d86bc6f6-da09-47ce-9c0c-1b10959d5d6f

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_70.hex_c7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfFell
import Theorems.hex_0c.hex_6d.Thm_UpperTheory_Esk_Dat_mk_smulO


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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.EllipticFixedPointTerms
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I]
namespace UpperTheory.Esk.EllipticFixedPointTerms
theorem _root_.solution (D : Dat F I Gf) {ι : Type} [Fintype ι] (a : ι → Gf) (γ : PG F) (ω : D.Om)
    (h : D.Te a γ.out (D.rep ω) ≠ 0) : ∃ i, γ • ω = ((D.rep ω * a i : Gf) : Gf ⧸ D.H) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨i, ?_⟩
  have hm : (D.rep ω)⁻¹ * (D.j γ.out)⁻¹ * D.rep ω * a i ∈ D.H := by
    by_contra hn
    exact hi (by simp [Dat.ee, hn])
  have e1 : ((γ.out : GL (Fin 2) F) : PG F) = γ := Quotient.out_eq γ
  have e2 : (show D.Om from ((D.rep ω : Gf) : Gf ⧸ D.H)) = ω := Quotient.out_eq ω
  have h2 : γ • ω = ((D.j γ.out * D.rep ω : Gf) : Gf ⧸ D.H) := by
    have h3 := D.mk_smulO γ.out (D.rep ω)
    rw [e1, e2] at h3
    exact h3
  rw [h2]
  refine QuotientGroup.eq.2 ?_
  simpa [_root_.mul_inv_rev, mul_assoc] using hm
end UpperTheory.Esk.EllipticFixedPointTerms
