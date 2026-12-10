-- Prove2me | Theorems.hex_3f.hex_e5.Thm_P2M_GlobalTheory_HeisTranslSum_isHalf_sub__18c6ff76bc3c
-- name    : P2M_GlobalTheory_HeisTranslSum_isHalf_sub__18c6ff76bc3c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T10:13:26.887814+00:00
-- url     : https://prove2.me/theorems/3fe5937a-12f4-5dcd-9c3f-515ae5e40511
-- title:
--   P2 M Global Theory Heis Transl Sum is Half sub  18c6ff76bc3c: P2 M Global Theory Heis Transl Sum is Half sub  18c6ff76bc3c
-- statement:
--   The P2 M Global Theory Heis Transl Sum is Half sub  18c6ff76bc3c construction uses the P2 M Global Theory Heis Transl Sum is Half sub  18c6ff76bc3c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumHeisenbergTranslatesBaseVectorEqCardSmul.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumHeisenbergTranslatesBaseVectorEqCardSmul.lean#L21-L23

import Mathlib
import Definitions.hex_df.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NabBaseChange
import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ActsLinOfSplitLin
import Definitions.hex_02.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdemSumMulOfSubset
import Definitions.hex_fa.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumHeisenbergTranslatesBaseVectorEqCardSmul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR
open Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.ConjTwist GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.OnTies GlobalTheory.OnCmp GlobalTheory.BaseCmp
open Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.HeisTranslSum

theorem P2M_GlobalTheory_HeisTranslSum_isHalf_sub__18c6ff76bc3c {D : D7} {m n : ℕ} {e : AE D} {u v : Mx D m n} (hu : IsHalf e u) (hv : IsHalf e v) :
    IsHalf e (u - v) := by sorry

alias «GlobalTheory».«HeisTranslSum».«isHalf_sub'» := P2M_GlobalTheory_HeisTranslSum_isHalf_sub__18c6ff76bc3c
