-- Prove2me | Theorems.hex_26.hex_79.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_hA_bw_bw
-- name    : Formalism.L2.SG.PoincareInHH.Cut.GU.hA_bw_bw
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T12:46:08.786795+00:00
-- url     : https://prove2.me/theorems/2679fecd-539d-5c8f-bf8b-2a5002ee4f7d
-- title:
--   GU: h A bw bw
-- statement:
--   The GU construction uses the h A bw bw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHGamUnipKuProj.lean#L106-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHGamUnipKuProj.lean#L106-L111

import Mathlib
import Definitions.hex_d6.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuDefs
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuProj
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
open Formalism.L2.SG.Pf.Level
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.PoincareInHH.Cut.GU.hA_bw_bw (i j : Fin D.R.k) : hA X.B.I (X.bw i) (X.bw j) = 0 := by sorry
