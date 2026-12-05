-- Prove2me | solution 2 for GlobalTheory.ThetaMove.int_mul_mem_lamOf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T12:07:03.560192+00:00
-- url     : https://prove2.me/submissions/9cc45416-a55a-42e8-9fd1-3ffb2cd9aab9

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_51.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticFormIntegralOfSelfDualPeriodLattices
import Theorems.hex_5f.hex_7e.Thm_GlobalTheory_ConjNorm_Inter_lam_mul_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
open GlobalTheory GlobalTheory.ThetaMove
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {N N' : ℕ}
theorem _root_.solution (a : 𝓞 D.host.K) {w : ℂ} (hw : w ∈ TaylorLogMetric.lamOf D cc δ) :
    D.host.φ₀ (((a : D.host.K) : D.host.E)) * w ∈ TaylorLogMetric.lamOf D cc δ := by
  first
  | exact (GlobalTheory.ConjNorm.Inter.lam_mul_mem a hw)
  | (intros; exact (GlobalTheory.ConjNorm.Inter.lam_mul_mem a hw))
  | (apply GlobalTheory.ConjNorm.Inter.lam_mul_mem <;> first | assumption | infer_instance)
