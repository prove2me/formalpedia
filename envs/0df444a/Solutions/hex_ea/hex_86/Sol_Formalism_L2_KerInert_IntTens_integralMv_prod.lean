-- Prove2me | solution 1 for Formalism.L2.KerInert.IntTens.integralMv_prod
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:53:49.001013+00:00
-- url     : https://prove2.me/submissions/10b4d335-8cec-4212-96cc-2d5da532b950

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_be.hex_0c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsIntTens
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_c7.hex_63.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KerJet
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_9b.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntTens
import Theorems.hex_cf.hex_ed.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_integralMv_mul
import Theorems.hex_15.hex_85.Thm_Formalism_L2_KerInert_IntTens_integralMv_one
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
variable {σ τ : Type*} {p : ℕ} [Fact p.Prime]
theorem solution {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ ℂ_[p])
    (h : ∀ i ∈ s, IntegralMv (F i)) : IntegralMv (∏ i ∈ s, F i) := by
  exact Finset.prod_induction _ IntegralMv (fun _ _ => integralMv_mul) integralMv_one h
