-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.unit_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:25:03.77027+00:00
-- url     : https://prove2.me/submissions/b4e097ce-32ed-4828-a4c3-26e851f856a9

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a3.hex_38.Thm_Formalism_MainNotions_BridgeLemma_alg_mem_O
import Theorems.hex_50.hex_3f.Thm_Formalism_MainNotions_BridgeLemma_cj_mem
import Theorems.hex_d4.hex_88.Thm_Formalism_MainNotions_BridgeLemma_mem_OF_of_alg
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} (A : ∀ p : HeightOneSpectrum (𝓞 F), LocAt F E sig p) (δ : ∀ p, (A p).Fp)
variable {A δ}
variable (H : DiffHyp A δ)
include H
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (p : HeightOneSpectrum (𝓞 F)) (ϖ : (A p).Fp) (hϖ0 : ϖ ≠ 0) (hϖ : valuation (A p).Fp ϖ < 1)
    (o : (A p).Ep) (ho : o ∈ (A p).O) :
    ∃ w' ∈ (A p).O, (1 + algebraMap _ _ ϖ * o) * w' = 1 := by
  set w : (A p).Ep := 1 + algebraMap _ _ ϖ * o with hw
  have hϖO : ϖ ∈ 𝒪[(A p).Fp] := by
    rw [Valuation.mem_integer_iff]; exact hϖ.le
  have hwO : w ∈ (A p).O := (A p).O.add_mem (A p).O.one_mem ((A p).O.mul_mem (alg_mem_O _ _ hϖO) ho)
  have hcw : (A p).cj w = 1 + algebraMap _ _ ϖ * (A p).cj o := by
    rw [hw, map_add, map_one, map_mul, AlgEquiv.commutes]
  obtain ⟨n, hn⟩ := H.cjfix p (w * (A p).cj w) (by rw [map_mul, H.cjcj]; ring)
  have hco := cj_mem (A p) o ho
  have h1 : algebraMap (A p).Fp (A p).Ep ((n - 1) * ϖ⁻¹) =
      o + (A p).cj o + algebraMap _ _ ϖ * (o * (A p).cj o) := by
    have h2 : algebraMap (A p).Fp (A p).Ep ϖ * algebraMap (A p).Fp (A p).Ep ϖ⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hϖ0, map_one]
    rw [map_mul, map_sub, map_one, hn, hcw, hw]
    linear_combination (o + (A p).cj o + algebraMap _ _ ϖ * (o * (A p).cj o)) * h2
  have h3 : (n - 1) * ϖ⁻¹ ∈ 𝒪[(A p).Fp] := by
    apply mem_OF_of_alg (A p)
    rw [h1]
    exact (A p).O.add_mem ((A p).O.add_mem ho hco) ((A p).O.mul_mem (alg_mem_O _ _ hϖO) ((A p).O.mul_mem ho hco))
  have h4 : valuation (A p).Fp (n - 1) < 1 := by
    rw [Valuation.mem_integer_iff, map_mul, map_inv₀] at h3
    have hv0 : 0 < valuation (A p).Fp ϖ := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hϖ0)
    have := (mul_inv_le_iff₀ hv0).1 h3
    rw [one_mul] at this
    exact lt_of_le_of_lt this hϖ
  have h5 : valuation (A p).Fp n = 1 := by
    have := Valuation.map_eq_of_sub_lt (valuation (A p).Fp) (x := 1) (y := n) (by rw [map_one]; exact h4)
    rwa [map_one] at this
  have hn0 : n ≠ 0 := by
    intro h0; rw [h0, map_zero] at h5; exact zero_ne_one h5
  have hni : n⁻¹ ∈ 𝒪[(A p).Fp] := by
    rw [Valuation.mem_integer_iff, map_inv₀, h5, inv_one]
  refine ⟨(A p).cj w * algebraMap _ _ n⁻¹, (A p).O.mul_mem (cj_mem _ _ hwO) (alg_mem_O _ _ hni), ?_⟩
  rw [← mul_assoc, ← hn, ← map_mul, mul_inv_cancel₀ hn0, map_one]
end Formalism.MainNotions.BridgeLemma
