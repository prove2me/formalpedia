-- Prove2me | solution 1 for P2M_LevelStatements_Lv_powerSeries_algHom_C__ee8ea706afa1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T20:25:49.435044+00:00
-- url     : https://prove2.me/submissions/68404e0d-bb28-476e-a2bf-dce712e80fe2

import Definitions.hex_ba.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstSectionStatement
import Definitions.hex_39.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PsCoprimeDvdSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelStatements LevelStatements.Lv
open PowerSeries IsLocalRing
namespace LevelStatements.Lv
theorem _root_.solution {O : Type} [CommRing O] (ψ : PowerSeries O →ₐ[O] PowerSeries O) (c : O) :
    ψ (C c) = C c := by
  first
  | exact ψ.commutes c
  | (have e : (C c : PowerSeries O) = c • (1 : PowerSeries O) := by
       rw [PowerSeries.smul_eq_C_mul, mul_one]
     rw [e, map_smul, map_one])
  | simpa using ψ.commutes c
end LevelStatements.Lv
