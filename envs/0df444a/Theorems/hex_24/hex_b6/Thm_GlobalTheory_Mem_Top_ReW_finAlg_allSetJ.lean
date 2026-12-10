-- Prove2me | Theorems.hex_24.hex_b6.Thm_GlobalTheory_Mem_Top_ReW_finAlg_allSetJ
-- name    : GlobalTheory.Mem.Top.ReW.finAlg_allSetJ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T11:50:15.630826+00:00
-- url     : https://prove2.me/theorems/24b68185-7a79-523d-8074-27ce3b26e358
-- title:
--   Re W: fin Alg all Set J
-- statement:
--   The Re W construction uses the fin Alg all Set J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GensJAlgebraic.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GensJAlgebraic.lean#L34-L41

import Mathlib
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_c2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColumnInputAssembled
import Definitions.hex_02.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegreeEqTotDeg
import Definitions.hex_db.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColInJetsIn
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawsOfOk
import Definitions.hex_81.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormsEquiv
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_e8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmInverseHalfDifferentMulRelativeDifferent
import Definitions.hex_b4.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GensJAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open Formalism.L2.Col (qOf rowSG cAof cBof IsSel QE)
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.ReW
open GlobalTheory.Mem.Col2.JetEx

theorem GlobalTheory.Mem.Top.ReW.finAlg_allSetJ (P : Pre) (J : AmbIn P.host) (χ : HChar P.host.E) {Ξ : Set (HChar P.host.E)} (h : Ξ.Finite) :
    FinAlg (allSetJ P J χ Ξ) := by sorry
