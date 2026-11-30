-- Prove2me | Theorems.hex_1c.hex_ce.Thm_Formalism_L2_Th1_B_KKer_not_in_kernel_of_multiplier_torsion
-- name    : Formalism.L2.Th1.B.KKer.not_in_kernel_of_multiplier_torsion
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:48:26.556394+00:00
-- url     : https://prove2.me/theorems/1cce7332-1b80-4d4a-97fe-9be1a6325e98
-- title:
--   KKer: not in kernel of multiplier torsion
-- statement:
--   The KKer construction uses the not in kernel of multiplier torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/NotInKernelOfMultiplierTorsion.lean#L131-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/NotInKernelOfMultiplierTorsion.lean#L131-L299

import Mathlib
import Definitions.hex_56.hex_6d.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalJ
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_1c.hex_3b.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftAnalyticW
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_80.hex_92.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementK
import Definitions.hex_36.hex_af.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_NotInKernelOfMultiplierTorsion
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.KKer
open Formalism.ELL (InFormalGroupPoints)
open Formalism.L2.Th1.F (MulStable IsKerReps)
open Formalism.L2.Th1.E (Unif ptW px IntCurve)
variable {L : PeriodPair} {ι : ℂ ≃+* ℂ_[2]} {W : WeierstrassCurve ℂ_[2]}
local notation "π" => ptW 2 L ι W
open Classical

theorem Formalism.L2.Th1.B.KKer.not_in_kernel_of_multiplier_torsion (h1 : TwoTorsionKernelUnique) (h2 : TorsBound) (h3 : KapNorm) (h4 : KappaSum)
    (hU : Unif 2 L ι W) (hW : IntCurve W) (ha1 : ‖W.a₁‖ = 1) (α : ℂ) (b : ℤ_[2]) (hα : α ≠ 0)
    (hst : MulStable L α) (hb : ι α = ((b : ℚ_[2]) : ℂ_[2])) (hb1 : ‖b‖ = 1) (t1 : ℂ)
    (hαt1 : α * t1 ∈ L.lattice) (ht1 : t1 ∉ L.lattice) : ¬ InFormalGroupPoints (π t1) := by sorry
