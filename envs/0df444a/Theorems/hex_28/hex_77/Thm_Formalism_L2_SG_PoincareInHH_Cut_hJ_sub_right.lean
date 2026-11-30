-- Prove2me | Theorems.hex_28.hex_77.Thm_Formalism_L2_SG_PoincareInHH_Cut_hJ_sub_right
-- name    : Formalism.L2.SG.PoincareInHH.Cut.hJ_sub_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T07:34:07.961069+00:00
-- url     : https://prove2.me/theorems/2877b3fa-f426-510a-8d5c-409b34e12bb3
-- title:
--   Cut: h J sub right
-- statement:
--   The Cut construction uses the h J sub right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHDef.lean#L227-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHDef.lean#L227-L228

import Mathlib
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace ComplexConjugate
open Matrix Finset
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.PoincareInHH.Cut.hJ_sub_right {n : ℕ} (ε : Fin n → Bool) (a b c : Fin n → ℂ) : hJ ε a (b - c) = hJ ε a b - hJ ε a c := by sorry
