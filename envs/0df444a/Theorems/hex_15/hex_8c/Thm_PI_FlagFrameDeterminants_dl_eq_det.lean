-- Prove2me | Theorems.hex_15.hex_8c.Thm_PI_FlagFrameDeterminants_dl_eq_det
-- name    : PI.FlagFrameDeterminants.dl_eq_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:35:38.239036+00:00
-- url     : https://prove2.me/theorems/158cd2b8-09a8-5420-87a4-283eaf9bf4ec
-- title:
--   Flag Frame Determinants: dl eq det
-- statement:
--   The Flag Frame Determinants construction uses the dl eq det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FrameDeterminant/FrameA.lean#L17-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FrameDeterminant/FrameA.lean#L17-L34

import Mathlib
import Definitions.hex_b8.hex_97.Def_Formalism_PeriodIntegrals_TripleFrameDeterminant
import Definitions.hex_7d.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDeterminant_LocalDet
import Definitions.hex_48.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameDeterminant_FrameA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PI PI.FlagFrameDeterminants
open Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T T' : E}

theorem PI.FlagFrameDeterminants.dl_eq_det (F : FlagG S r T) (F' : FlagG S r T') {j : ℕ} (hj : j ≤ r) :
    (Matrix.of fun a b : Fin j => S.hT (F.e (Fin.castLE hj a)) (F'.e (Fin.castLE hj b))).det =
      Dl F F' j := by sorry
