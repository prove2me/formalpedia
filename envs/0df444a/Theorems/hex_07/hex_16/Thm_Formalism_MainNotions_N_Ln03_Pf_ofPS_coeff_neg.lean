-- Prove2me | Theorems.hex_07.hex_16.Thm_Formalism_MainNotions_N_Ln03_Pf_ofPS_coeff_neg
-- name    : Formalism.MainNotions.N.Ln03.Pf.ofPS_coeff_neg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:33:36.746862+00:00
-- url     : https://prove2.me/theorems/0716b86d-b09e-5214-8bd3-46a49dfc3db8
-- title:
--   Pf: of PS coeff neg
-- statement:
--   The Pf construction uses the of PS coeff neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvDelta.lean#L71-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvDelta.lean#L71-L77

import Definitions.hex_76.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEvalPsPi
import Definitions.hex_f8.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvDelta
import Theorems.hex_ab.hex_b4.Thm_Formalism_ExponentWindows_G_BR_ofPS_coeff_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct Formalism.MainNotions.N.Ln03
variable {LL Ks : Type} [Field LL] [CommRing Ks] [Algebra LL Ks]

theorem Formalism.MainNotions.N.Ln03.Pf.ofPS_coeff_neg {R : Type} [CommRing R] (x : PowerSeries R) {i : ℤ} (hi : i < 0) :
    (HahnSeries.ofPowerSeries ℤ R x).coeff i = 0 := by sorry
