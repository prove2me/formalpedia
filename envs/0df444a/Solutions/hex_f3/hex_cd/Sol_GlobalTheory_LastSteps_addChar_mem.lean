-- Prove2me | solution 1 for GlobalTheory.LastSteps.addChar_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:30:02.815433+00:00
-- url     : https://prove2.me/submissions/3273aafb-cdcb-4a0d-bd67-c6c3c6e7fae7

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Theorems.hex_46.hex_9c.Thm_GlobalTheory_LastSteps_mem_Zmu_of_pow
import Theorems.hex_f8.hex_43.Thm_GlobalTheory_TopStep_qOf_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TopStep GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
noncomputable section
open GlobalTheory GlobalTheory.LastSteps
variable {K : Type} [Field K]
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.LastSteps
theorem _root_.solution (ψ : AddChar (𝓞 E ⧸ P.asIdeal) K) (c : 𝓞 E ⧸ P.asIdeal) : ψ c ∈ Zmu K (qOf P) := by
  refine mem_Zmu_of_pow ?_
  have h0 : ((qOf P : ℕ) : 𝓞 E ⧸ P.asIdeal) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P.asIdeal)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 qOf_mem
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, h0, zero_mul, AddChar.map_zero_eq_one]
end GlobalTheory.LastSteps
