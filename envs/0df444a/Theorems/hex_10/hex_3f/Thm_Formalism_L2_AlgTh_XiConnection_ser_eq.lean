-- Prove2me | Theorems.hex_10.hex_3f.Thm_Formalism_L2_AlgTh_XiConnection_ser_eq
-- name    : Formalism.L2.AlgTh.XiConnection.ser_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:15:56.489903+00:00
-- url     : https://prove2.me/theorems/103f9764-ba34-505d-921c-8aac9b5fda09
-- title:
--   Xi Connection: ser eq
-- statement:
--   The Xi Connection construction uses the ser eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/XiConn.lean#L272-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/XiConn.lean#L272-L313

import Definitions.hex_d5.hex_ee.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementD
import Definitions.hex_cd.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensZEt
import Definitions.hex_7c.hex_9b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensorFourthPowerScaling
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_0e.hex_1d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_NormLtOne
import Definitions.hex_af.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_SubstSingleVar
import Definitions.hex_43.hex_f7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_GramFrameCompositionMvExpFact
import Definitions.hex_f5.hex_3e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_IntOpTwoFreeOf
import Definitions.hex_53.hex_51.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_XiConn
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
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps imgLat Th alphaQ opU taylorMv
  dualLat linSubst relIdx)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.G (linSub)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)

theorem Formalism.L2.AlgTh.XiConnection.ser_eq {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) {n : Type} [Fintype n] [DecidableEq n]
    (h : Matrix n n ℂ) (θ : (n → ℂ) → ℂ) (hθ : AnalyticOnNhd ℂ θ Set.univ) {κx κ' : Type} [Fintype κx] [Fintype κ']
    (F : (n → ℂ) → ℂ) (r : κx → ℂ) (t : κx → n → ℂ) (co : κ' → ℂ) (pt : κ' → n → ℂ) (s : ℂ)
    (hfun : (fun z => ∑ k, r k * opU (matH h) (t k) F z) = fun z => ∑ kb, co kb * opU (matH h) (pt kb) θ (s • z))
    {J ν : Type} [Fintype J] [Fintype ν] (v : J → n → ℂ) (A : J → ν → ℂ_[p]) :
    serLin ι h F r t (frameM (ι : ℂ →+* ℂ_[p]) v A) =
      thetaLin (ι : ℂ →+* ℂ_[p]) h θ (fun kb => ι (co kb)) pt
        (frameM (ι : ℂ →+* ℂ_[p]) v (fun j x => ι s * A j x)) := by sorry
