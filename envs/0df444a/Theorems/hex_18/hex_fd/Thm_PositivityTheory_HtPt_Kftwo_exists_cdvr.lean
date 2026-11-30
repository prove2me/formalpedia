-- Prove2me | Theorems.hex_18.hex_fd.Thm_PositivityTheory_HtPt_Kftwo_exists_cdvr
-- name    : PositivityTheory.HtPt.Kftwo.exists_cdvr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:24:15.596992+00:00
-- url     : https://prove2.me/theorems/18fd673a-f231-4f98-bf9f-4c44f165a783
-- title:
--   Kftwo: exists cdvr
-- statement:
--   The Kftwo construction uses the exists cdvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoExt.lean#L47-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoExt.lean#L47-L75

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_CompletionDVR
import Definitions.hex_2f.hex_42.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Formalism.L2.Pj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kftwo

theorem PositivityTheory.HtPt.Kftwo.exists_cdvr {V K K' : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [CharZero K]
    [Algebra V K] [IsFractionRing V K] [Field K'] [Algebra K K'] [FiniteDimensional K K'] :
    ∃ (T : CDVR) (g : V →+* T.V) (j : K' →+* T.Fr), IsLocalHom g ∧
      (algebraMap T.V T.Fr).comp g = (j.comp (algebraMap K K')).comp (algebraMap V K) := by sorry
