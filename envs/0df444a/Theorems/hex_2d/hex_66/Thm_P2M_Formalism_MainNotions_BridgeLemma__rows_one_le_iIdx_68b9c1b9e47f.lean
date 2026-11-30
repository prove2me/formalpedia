-- Prove2me | Theorems.hex_2d.hex_66.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_iIdx_68b9c1b9e47f
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_iIdx_68b9c1b9e47f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:01:03.591135+00:00
-- url     : https://prove2.me/theorems/2d669dd1-3330-51e6-ba86-b67f7d831c18
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows one le i Idx 68b9c1b9e47f: P2 M Formalism Main Notions Bridge Lemma  rows one le i Idx 68b9c1b9e47f
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows one le i Idx 68b9c1b9e47f construction uses the P2 M Formalism Main Notions Bridge Lemma  rows one le i Idx 68b9c1b9e47f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsCnt.lean#L543-L551
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsCnt.lean#L543-L551

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_c2.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsCnt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : TermTie D} {u u' : D.what₂.Word}

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_iIdx_68b9c1b9e47f (hP : PrimeHyp D u (Tu D u')) (Λ : UnitaryVolumeMass.Lt D) (F : UnitaryVolumeMass.Fl D (Tu D u)) (F' : UnitaryVolumeMass.Fl D (Tu D u'))
    (hF : FixedHyp D Λ F) (hT : IsTerm Λ (gS D) F F') : (1 : ℝ) ≤ (iIdx Λ (gS D) F F' : ℝ) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_one_le_iIdx» := P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_iIdx_68b9c1b9e47f
