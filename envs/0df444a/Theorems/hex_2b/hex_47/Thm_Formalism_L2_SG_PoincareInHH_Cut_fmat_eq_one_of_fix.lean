-- Prove2me | Theorems.hex_2b.hex_47.Thm_Formalism_L2_SG_PoincareInHH_Cut_fmat_eq_one_of_fix
-- name    : Formalism.L2.SG.PoincareInHH.Cut.fmat_eq_one_of_fix
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:09:11.441585+00:00
-- url     : https://prove2.me/theorems/2b47667b-2d5d-59c2-ab98-f3f8fb86558d
-- title:
--   Cut: fmat eq one of fix
-- statement:
--   The Cut construction uses the fmat eq one of fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHFinOrd.lean#L185-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHFinOrd.lean#L185-L198

import Mathlib
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_ee.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ReHermitianCombinationNonpos
import Definitions.hex_a6.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHFinOrd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf
open Matrix NumberField
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem Formalism.L2.SG.PoincareInHH.Cut.fmat_eq_one_of_fix (g : X.B.I.Gf) (hg : ∀ y, X.B.I.fmat g *ᵥ incl X.B.I (X.crd y) = incl X.B.I (X.crd y)) :
    g = 1 := by sorry
