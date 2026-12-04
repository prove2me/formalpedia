-- Prove2me | Theorems.hex_33.hex_48.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_gamUnipKu_of_projModG
-- name    : Formalism.L2.SG.PoincareInHH.Cut.GU.gamUnipKu_of_projModG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T12:45:39.123794+00:00
-- url     : https://prove2.me/theorems/33486057-e2b6-52f1-bd0a-a1a8408d3905
-- title:
--   GU: gam Unip Ku of proj Mod G
-- statement:
--   The GU construction uses the gam Unip Ku of proj Mod G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHGamUnipKuDefs.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHGamUnipKuDefs.lean#L33-L35

import Mathlib
import Definitions.hex_a6.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHFinOrd
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_d6.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.PoincareInHH.Cut.GU
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem Formalism.L2.SG.PoincareInHH.Cut.GU.gamUnipKu_of_projModG (hK : X.LevelSubgroupCharacter) (hP : ProjModG X) (hC : CoreOfProj X) (hG : GlobalCondition X u hK)
    (hL : LatOfLattice X u) : GamUnipKu X u hK := by sorry
