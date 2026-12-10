-- Prove2me | Theorems.hex_28.hex_ab.Thm_Formalism_L2_Col_th_ga
-- name    : Formalism.L2.Col.th_ga
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T14:15:53.549675+00:00
-- url     : https://prove2.me/theorems/28ab31ab-f6c0-5069-b0bb-2ab4002a42ce
-- title:
--   Col: th ga
-- statement:
--   The Col construction uses the th ga property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoordLatticeSelfDualAuxiliary.lean#L86-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoordLatticeSelfDualAuxiliary.lean#L86-L89

import Definitions.hex_ab.hex_ca.Def_Formalism_LocalToGlobal_Columns_LevPackPSameCar
import Definitions.hex_84.hex_21.Def_Formalism_LocalToGlobal_Columns_LastVectorMemSpan
import Definitions.hex_83.hex_aa.Def_Formalism_LocalToGlobal_Columns_TiedXpU
import Definitions.hex_0f.hex_43.Def_Formalism_LocalToGlobal_Columns_CharactersLevelZeroAgree
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_CoordLatticeSelfDualAuxiliary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurjP d)

theorem Formalism.L2.Col.th_ga (u : d.what₂.Word) (c : PCl d) :
    ((tildeLatticeAgreement a hS hH hP u).ga c).1 = Formalism.L2.Forms.reGL (CF.rankN (d.colRec a) d.R.m le_rfl) _
      (Formalism.L2.Herm.toGLb (d.sp.X d.R.m).frame ((levelExponentAtT a hS hH hP u).tilG c).1) := by sorry
