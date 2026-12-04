-- Prove2me | Theorems.hex_22.hex_78.Thm_Formalism_L2_SG_Pf_Carrier_CarPinVt_hsSum_conj
-- name    : Formalism.L2.SG.Pf.Carrier.CarPinVt.hsSum_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:34:14.042317+00:00
-- url     : https://prove2.me/theorems/22787f94-88b3-522f-bb5c-dcd2c3555f19
-- title:
--   Car Pin Vt: hs Sum conj
-- statement:
--   The Car Pin Vt construction uses the hs Sum conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarPinVt.lean#L41-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarPinVt.lean#L41-L53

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

theorem Formalism.L2.SG.Pf.Carrier.CarPinVt.hsSum_conj {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup V']
    [InnerProductSpace ℂ V'] [FiniteDimensional ℂ V'] [FiniteDimensional ℂ Wp]
    (e : Wp ≃ₗᵢ[ℂ] V) (e' : Wq ≃ₗᵢ[ℂ] V') (M M' : Wq →L[ℂ] Wp) :
    ∑ j, ⟪((e.toContinuousLinearEquiv : Wp →L[ℂ] V).comp (M.comp (e'.symm.toContinuousLinearEquiv : V' →L[ℂ] Wq)))
        (stdOrthonormalBasis ℂ V' j),
      ((e.toContinuousLinearEquiv : Wp →L[ℂ] V).comp (M'.comp (e'.symm.toContinuousLinearEquiv : V' →L[ℂ] Wq)))
        (stdOrthonormalBasis ℂ V' j)⟫_ℂ =
    ∑ j, ⟪M (stdOrthonormalBasis ℂ Wq j), M' (stdOrthonormalBasis ℂ Wq j)⟫_ℂ := by sorry
