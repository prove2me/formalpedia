-- Prove2me | Theorems.hex_28.hex_21.Thm_Formalism_L2_SG_Pf_Carrier_CarPinVt_inner_hsVec
-- name    : Formalism.L2.SG.Pf.Carrier.CarPinVt.inner_hsVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:35:11.214981+00:00
-- url     : https://prove2.me/theorems/2821f84b-2fa4-55eb-9643-cdf2ee2802d2
-- title:
--   Car Pin Vt: inner hs Vec
-- statement:
--   The Car Pin Vt construction uses the inner hs Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarPinVt.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarPinVt.lean#L26-L30

import Mathlib
import Definitions.hex_05.hex_bd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinVtCore
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_9b.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinVt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.CarPinVt
open Formalism.L2.SG.RealObj
variable {Wq Wp : Type*} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]

theorem Formalism.L2.SG.Pf.Carrier.CarPinVt.inner_hsVec {Wq Wp : Type} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
    [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] (A A' : Wq →L[ℂ] Wp) :
    ⟪Formalism.FourierDecayAlt.B.hsVec A, Formalism.FourierDecayAlt.B.hsVec A'⟫_ℂ =
      ∑ j, ⟪A (stdOrthonormalBasis ℂ Wq j), A' (stdOrthonormalBasis ℂ Wq j)⟫_ℂ := by sorry
