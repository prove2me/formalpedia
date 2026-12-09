-- Prove2me | solution 1 for Formalism.L2.Ker.mh_val_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T18:41:09.060883+00:00
-- url     : https://prove2.me/submissions/2ce30fc6-0d02-4428-a110-da141bd3ff9f

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_b7.hex_86.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_HilbertNinetyNormOne
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_4d.hex_06.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_hs1
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
namespace Formalism.L2.Ker
theorem _root_.solution {w : E} (hI : IntAt P w) (h0 : redP P w = 0) : P.valuation E w < 1 := by
  haveI := P.isMaximal
  letI := Ideal.Quotient.field P.asIdeal
  have hex : ∃ c : 𝓞 E ⧸ P.asIdeal, ∃ r s : 𝓞 E, s ∉ P.asIdeal ∧ algebraMap (𝓞 E) E s * w = algebraMap (𝓞 E) E r ∧
      Ideal.Quotient.mk P.asIdeal s * c = Ideal.Quotient.mk P.asIdeal r := by
    obtain ⟨r, s, hs, hrs⟩ := hI
    have hs0 : Ideal.Quotient.mk P.asIdeal s ≠ 0 := fun h => hs (Ideal.Quotient.eq_zero_iff_mem.mp h)
    refine ⟨Ideal.Quotient.mk P.asIdeal r * (Ideal.Quotient.mk P.asIdeal s)⁻¹, r, s, hs, hrs, ?_⟩
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
  unfold redP at h0
  rw [dif_pos hex] at h0
  obtain ⟨r', s', hs', hrs', hmk⟩ := hex.choose_spec
  rw [h0, mul_zero] at hmk
  have hr' : r' ∈ P.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp hmk.symm
  have hs1 : P.valuation E (algebraMap (𝓞 E) E s') = 1 := (le_antisymm (P.valuation_le_one s') (not_lt.mp (fun h => hs' ((P.valuation_lt_one_iff_mem s').mp h))))
  have h5 := congrArg (P.valuation E) hrs'
  rw [map_mul, hs1, one_mul] at h5
  rw [h5]
  exact (P.valuation_lt_one_iff_mem r').mpr hr'
end Formalism.L2.Ker
