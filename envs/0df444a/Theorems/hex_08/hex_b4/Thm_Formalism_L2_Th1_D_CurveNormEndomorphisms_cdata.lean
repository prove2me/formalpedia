-- Prove2me | Theorems.hex_08.hex_b4.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_cdata
-- name    : Formalism.L2.Th1.D.CurveNormEndomorphisms.cdata
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:15:36.832713+00:00
-- url     : https://prove2.me/theorems/08b457d1-bf37-438d-b717-725d04b219a1
-- title:
--   Curve Norm Endomorphisms: cdata
-- statement:
--   The Curve Norm Endomorphisms construction uses the cdata property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/SecondLogDerivativeUnique.lean#L136-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/SecondLogDerivativeUnique.lean#L136-L197

import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_b2.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_HomotheticLatticeIntegralS2
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq UnrOK)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension omegaK)
open Formalism.L2.Th1.A (shortW logSer expSer wpReg xS xPlus)
open Formalism.L2.Th1.C (HasSecondLogDeriv wpShift IsEndoZ IsEndoCurve wTr)
open Formalism.L2.Th1.D.CurveNormEndomorphisms

theorem Formalism.L2.Th1.D.CurveNormEndomorphisms.cdata {dK : ℕ} (L : PeriodPair) (hmod : dK % 4 = 3) (hCM : Formalism.L2.Th1.CM.HasCMBy dK L)
    (m n : ℤ) (hN : normInt dK m n ≠ 0) :
    ∃ (S : Finset ℂ) (neg : S → S), ((S.card : ℤ) + 1 = normInt dK m n) ∧
      (∀ P : S, ((S.card + 1 : ℕ) : ℂ) * (P : ℂ) ∈ L.lattice ∧ (P : ℂ) ∉ L.lattice) ∧
      (∀ P : S, L.weierstrassP (neg P : ℂ) = L.weierstrassP (P : ℂ) ∧
        L.derivWeierstrassP (neg P : ℂ) = -L.derivWeierstrassP (P : ℂ)) ∧
      IsEndoZ (Formalism.L2.Th1.F.pSeries L) neg (fun P : S => L.weierstrassP (P : ℂ))
        (fun P : S => Formalism.L2.Th1.F.taylor0 (fun z => L.weierstrassP (z + (P : ℂ))))
        ((m : ℂ) + (n : ℂ) * omegaK dK) ∧
      ((m : ℂ) + (n : ℂ) * omegaK dK) * ((m : ℂ) + (n : ℂ) * (1 - omegaK dK)) = (S.card : ℂ) + 1 ∧
      ((m : ℂ) + (n : ℂ) * omegaK dK) *
          (((m : ℂ) + (n : ℂ) * omegaK dK) - ((m : ℂ) + (n : ℂ) * (1 - omegaK dK))) *
          Formalism.L2.Th1.F.s2 L = ∑ P : S, L.weierstrassP (P : ℂ) := by sorry
