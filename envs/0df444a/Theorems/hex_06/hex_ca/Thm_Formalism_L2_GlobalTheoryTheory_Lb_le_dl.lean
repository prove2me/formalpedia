-- Prove2me | Theorems.hex_06.hex_ca.Thm_Formalism_L2_GlobalTheoryTheory_Lb_le_dl
-- name    : Formalism.L2.GlobalTheoryTheory.Lb_le_dl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T17:22:52.382044+00:00
-- url     : https://prove2.me/theorems/06cae604-7ad8-5b4a-8088-1e36c41bfe0b
-- title:
--   Global Theory Theory: Lb le dl
-- statement:
--   The Global Theory Theory construction uses the Lb le dl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/LevelZeroClassLatticeIntegral.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/LevelZeroClassLatticeIntegral.lean#L20-L22

import Definitions.hex_b2.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfHermitian
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_a0.hex_0e.Def_Formalism_LocalToGlobal_GlobalTheory_LevelZeroClassLatticeIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.UG Formalism.UG.CS Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Herm Formalism.L2.GlobalTheoryTheory.Comp
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.Lb_le_dl {D : D7} (H : HermCols D) (u : D.what₂.Word) :
    (H.lev0 u).Lb ≤ dl D.sp.cm.sig (K0 D).J (H.lev0 u).Lb := by sorry
