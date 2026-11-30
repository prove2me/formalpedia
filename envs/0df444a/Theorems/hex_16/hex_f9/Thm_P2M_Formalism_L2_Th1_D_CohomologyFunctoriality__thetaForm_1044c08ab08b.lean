-- Prove2me | Theorems.hex_16.hex_f9.Thm_P2M_Formalism_L2_Th1_D_CohomologyFunctoriality__thetaForm_1044c08ab08b
-- name    : P2M_Formalism_L2_Th1_D_CohomologyFunctoriality__thetaForm_1044c08ab08b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:03:59.78408+00:00
-- url     : https://prove2.me/theorems/16f91d5f-b2cf-4d16-bb61-57c95d7d016b
-- title:
--   P2 M Formalism L2 Th1 D Cohomology Functoriality  theta Form 1044c08ab08b: P2 M Formalism L2 Th1 D Cohomology Functoriality  theta Form 1044c08ab08b
-- statement:
--   The P2 M Formalism L2 Th1 D Cohomology Functoriality  theta Form 1044c08ab08b construction uses the P2 M Formalism L2 Th1 D Cohomology Functoriality  theta Form 1044c08ab08b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/ThetaIntegerIsSSubstitution.lean#L173-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/ThetaIntegerIsSSubstitution.lean#L173-L201

import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_1c.hex_08.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_ThetaInZIsThetaLog
import Definitions.hex_02.hex_8d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementC
import Definitions.hex_c5.hex_6f.Def_Formalism_GaussJetBounds_ThmAEntryFull
import Definitions.hex_f9.hex_e9.Def_Formalism_GaussJetBounds_OneLetterGauss
import Definitions.hex_dc.hex_08.Def_Formalism_GaussJetBounds_ThmAGauss
import Definitions.hex_ad.hex_63.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_ThetaLogIsSubst
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_cf.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ThetaIntegerIsSSubstitution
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
open Formalism.DworkPowerSeriesWeights (Integral mvExp torus BHyp Unram entLog oneLog thetaZ thetaOne frameJet frameJetOne
  nablaO)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq DivAB d1 swap2 UnrOK IsLawOfLog BetaHyp OmOK lamF thetaLog sSub zLin)
open Formalism.L2.Th1.D.CohomologyFunctoriality₂

theorem P2M_Formalism_L2_Th1_D_CohomologyFunctoriality__thetaForm_1044c08ab08b (l : ℕ) [Fact l.Prime] (K0 : Type) [NormedField K0] [IsUltrametricDist K0]
    [CharZero K0] (σ : K0 →+* K0) (hU : UnrOK K0 l σ) (j : K0 →+* ℂ_[l]) (hj : ∀ a, ‖j a‖ = ‖a‖)
    (F : MvPowerSeries (Fin 2) K0) (hF : IsLawOfLog l F) (be0 : MvPowerSeries (Fin 2) K0)
    (hF1 : F1 F be0) (hF2 : F2 l σ be0) (d N0 N1 : ℕ) [NeZero d] (hd2 : 2 ≤ d) (hde : Even d)
    (ι : Type) [Fintype ι] [DecidableEq ι] (om oms : ι → K0) (hO : OwOK d σ om oms)
    (hT : TrDual d σ om oms) (hζ : ∃ ζ : K0, IsPrimitiveRoot ζ (l ^ d - 1))
    (U0 Φ : MvPowerSeries (Bool × ι × Fin N0 × Fin N1) ℂ_[l]) (hU0 : Integral U0)
    (hΦ0 : MvPowerSeries.constantCoeff Φ = 0) (hΦ : Simeq Φ (sumE (MvPowerSeries.map j be0))) :
    ∃ (K1 : Subfield ℂ_[l]) (ζ : ℂ_[l]) (be : MvPowerSeries (ZMod d) ℂ_[l])
      (g : Formalism.DworkPowerSeriesWeights.ZV d N0 N1 → MvPowerSeries (Formalism.DworkPowerSeriesWeights.ZV d N0 N1) ℂ_[l])
      (U : MvPowerSeries (Formalism.DworkPowerSeriesWeights.ZV d N0 N1) ℂ_[l]),
      Unram l K1 ∧ IsPrimitiveRoot ζ (l ^ d - 1) ∧ BHyp l d K1 ζ be ∧
      (∀ y, MvPowerSeries.constantCoeff (g y) = 0) ∧
      (∀ y, MvPowerSeries.subst g (entLog (K := ℂ_[l]) l y) = MvPowerSeries.X y) ∧ Integral U ∧
      thetaInZ l j σ om oms (mvExp (-Φ) * U0) = thetaZ g U (-1) be := by sorry

alias «Formalism».«L2».«Th1».«D».«CohomologyFunctoriality₂».«thetaForm» := P2M_Formalism_L2_Th1_D_CohomologyFunctoriality__thetaForm_1044c08ab08b
