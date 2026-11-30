-- Prove2me | Theorems.hex_32.hex_2e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DefiniteFormInstances_isBaseChange_embAV
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.DefiniteFormInstances.isBaseChange_embAV
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:38:52.65613+00:00
-- url     : https://prove2.me/theorems/322e6b6e-83e6-52e8-ac77-a19f9901297c
-- title:
--   Definite Form Instances: is Base Change emb AV
-- statement:
--   The Definite Form Instances construction uses the is Base Change emb AV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/DefiniteFormInstances.lean#L106-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/DefiniteFormInstances.lean#L106-L116

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_67.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DefiniteFormInstances
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DefiniteFormInstances
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions

theorem GlobalTheory.IndefiniteRowSideFullHecke.DefiniteFormInstances.isBaseChange_embAV {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
    (B : NBC A) (i : N.Loc) (P : A.AV i) (Pa : List (Part A.CG)) :
    IsBaseChange B (N.j i) (B.embAV i P) Pa ↔ Formalism.MainNotions.N.IsBCV N A i P Pa := by sorry
