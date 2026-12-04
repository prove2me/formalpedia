-- Prove2me | Theorems.hex_09.hex_bf.Thm_Formalism_FourierDecayAlt_P_CutMP_En_parseval
-- name    : Formalism.FourierDecayAlt.P.CutMP.En.parseval
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:49:28.217196+00:00
-- url     : https://prove2.me/theorems/09bf733e-b321-5d2a-a42a-fa64eea4ea39
-- title:
--   En: parseval
-- statement:
--   The En construction uses the parseval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEnBetaFrame.lean#L26-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEnBetaFrame.lean#L26-L34

import Definitions.hex_3d.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnTrSmooth
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_d0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCutoffLimit
import Definitions.hex_10.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnBetaFrame
import Theorems.hex_73.hex_50.Thm_Formalism_FourierDecayAlt_P_HLsc_parseval
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt MeasureTheory
open Formalism.REAL Formalism.QuantumDeterminants
open NumberField
open scoped ContDiff ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.En
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.En.parseval {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {ι : Type} [Fintype ι] (e : ι → (W →L[ℂ] V))
    (X Y : W →L[ℂ] V) (hX : X = ∑ ρ, inner ℂ (B.hsVec (e ρ)) (B.hsVec X) • e ρ) :
    inner ℂ (B.hsVec Y) (B.hsVec X) =
      ∑ ρ, inner ℂ (B.hsVec (e ρ)) (B.hsVec X) * conj (inner ℂ (B.hsVec (e ρ)) (B.hsVec Y)) := by sorry
