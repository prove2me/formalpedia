-- Prove2me | Theorems.hex_3d.hex_73.Thm_Formalism_MainNotions_ColumnSystems_Pf_kf_coarseA_le
-- name    : Formalism.MainNotions.ColumnSystems.Pf.kf_coarseA_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:23:24.376642+00:00
-- url     : https://prove2.me/theorems/3d735c4a-278c-53a5-9887-25e45a2c8bed
-- title:
--   Pf: kf coarse A le
-- statement:
--   The Pf construction uses the kf coarse A le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/KeptFin.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/KeptFin.lean#L9-L11

import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.Pf.kf_coarseA_le {s r p : ℕ} (S : SegData s) (b : SegBlock s r) (i : Fin s) : coarseA p S b i ≤ S.bTop i := by sorry
