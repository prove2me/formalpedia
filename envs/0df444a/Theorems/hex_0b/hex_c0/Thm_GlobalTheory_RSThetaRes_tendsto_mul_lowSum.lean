-- Prove2me | Theorems.hex_0b.hex_c0.Thm_GlobalTheory_RSThetaRes_tendsto_mul_lowSum
-- name    : GlobalTheory.RSThetaRes.tendsto_mul_lowSum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:45:09.432214+00:00
-- url     : https://prove2.me/theorems/0bc07336-fa76-5698-95de-bac1a41b9c57
-- title:
--   RSTheta Res: tendsto mul low Sum
-- statement:
--   The RSTheta Res construction uses the tendsto mul low Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TendstoResidueTermRankinSelbergInnerProduct.lean#L97-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TendstoResidueTermRankinSelbergInnerProduct.lean#L97-L113

import Mathlib
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DifferentiableIntegralMulCpow
import Definitions.hex_49.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegrableOnAbsDetRpowLeOneFundamentalDomain
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TendstoResidueTermRankinSelbergInnerProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CuspRep GlobalTheory.UnitaryBC GroundTheory.Global.IdeleGroup Formalism.L2.Host
open GlobalTheory.CuspRep.CuspidalL2GL
open scoped nonZeroDivisors ENNReal
open GlobalTheory GlobalTheory.RSThetaRes

theorem GlobalTheory.RSThetaRes.tendsto_mul_lowSum {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    Tendsto (fun s : ℝ => s * lowSum (Real.exp L) s t) (𝓝[>] 0) (𝓝 (1 / L)) := by sorry
