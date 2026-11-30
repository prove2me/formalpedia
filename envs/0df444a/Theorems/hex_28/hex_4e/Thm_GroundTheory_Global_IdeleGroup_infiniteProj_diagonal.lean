-- Prove2me | Theorems.hex_28.hex_4e.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_diagonal
-- name    : GroundTheory.Global.IdeleGroup.infiniteProj_diagonal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:17:18.873267+00:00
-- url     : https://prove2.me/theorems/284e33f5-85ea-53a4-a239-437c4235297d
-- title:
--   Idele Group: infinite Proj diagonal
-- statement:
--   The Idele Group construction uses the infinite Proj diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SplittingFromInequality.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SplittingFromInequality.lean#L22-L25

import Mathlib
import Definitions.hex_f3.hex_f9.Def_GroundTheory_GlobalFields_FirstInequalityStatement
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_31.hex_2c.Def_GroundTheory_GlobalFields_Adele_WeakApproxUnits
import Definitions.hex_03.hex_b5.Def_GroundTheory_GlobalFields_SplittingFromInequality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField Filter Topology
open SemiLocal IdeleNorm
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]

theorem GroundTheory.Global.IdeleGroup.infiniteProj_diagonal (w : InfinitePlace K) (a : Kˣ) :
    IdeleGroup.infiniteProj w (IdeleGroup.diagonal K a) =
      Units.map (algebraMap K w.Completion).toMonoidHom a := by sorry
