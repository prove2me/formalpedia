-- Prove2me | solution 1 for Formalism.L2.KerInert.IntTens.hYY_sglB
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:58:29.520484+00:00
-- url     : https://prove2.me/submissions/b0cd3c5b-8944-4c83-987c-d0089bf0c3cd

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_be.hex_0c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsIntTens
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_c7.hex_63.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KerJet
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_9b.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntTens
import Theorems.hex_0d.hex_8e.Thm_Formalism_L2_KerInert_IntTens_sglB_mul_conj
import Theorems.hex_65.hex_95.Thm_Formalism_L2_KerInert_IntTens_sum_sglB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.IntTens
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
variable {D : D7} {N N' n n' m m' : ℕ} (eR : Fin N' ≃ Fin n' × Fin m') (eC : Fin N ≃ Fin n × Fin m)
theorem solution (I J I' J') (A A' : Matrix (Fin m') (Fin m) D.host.E) :
    hYY D (sglB (D := D) eR eC I J A) (sglB (D := D) eR eC I' J' A') = if I = I' ∧ J = J' then hYY D A A' else 0 := by
  unfold hYY
  simp_rw [sglB_mul_conj]
  split_ifs with h
  · rw [sum_sglB]; rfl
  · simp
