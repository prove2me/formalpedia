-- Prove2me | Theorems.hex_1e.hex_cd.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_aL_zero
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.en_aL_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:19:56.447391+00:00
-- url     : https://prove2.me/theorems/1ecd4b11-d67c-5433-ae0e-2f57b134c249
-- title:
--   Pf: en a L zero
-- statement:
--   The Pf construction uses the en a L zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EnInParamKProd.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EnInParamKProd.lean#L54-L55

import Definitions.hex_7f.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FacEmbDomain
import Definitions.hex_89.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnInParamKProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable (p : ℕ) [Fact p.Prime] (K1 : Type) [Field K1] [Algebra (K0 p) K1]
variable {ι : Type}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.en_aL_zero (i : ι) : MvPowerSeries.constantCoeff (en_aL p K1 i) = 0 := by sorry
