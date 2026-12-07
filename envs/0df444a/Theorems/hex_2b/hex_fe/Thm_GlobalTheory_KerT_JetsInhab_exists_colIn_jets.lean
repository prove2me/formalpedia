-- Prove2me | Theorems.hex_2b.hex_fe.Thm_GlobalTheory_KerT_JetsInhab_exists_colIn_jets
-- name    : GlobalTheory.KerT.JetsInhab.exists_colIn_jets
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:10.108778+00:00
-- url     : https://prove2.me/theorems/2bfe6c28-5223-5764-9982-97a9b1618821
-- title:
--   Jets Inhab: exists col In jets
-- statement:
--   The Jets Inhab construction uses the exists col In jets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsHypJetsAll.lean#L73-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsHypJetsAll.lean#L73-L115

import Mathlib
import Definitions.hex_1b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_JetsAllOfColIn
import Definitions.hex_db.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColInJetsIn
import Definitions.hex_c2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColumnInputAssembled
import Definitions.hex_10.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardDvdCardGL
import Definitions.hex_93.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHFrameDtPackPre
import Definitions.hex_25.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsHypJetsAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory GlobalTheory.KerT
open GlobalTheory.KerT.JetsInhab
open GlobalTheory.Mem GlobalTheory.Mem.Col2

theorem GlobalTheory.KerT.JetsInhab.exists_colIn_jets : ∃ (B : GlobalTheory.Mem.Base) (X : PreX B.toPre) (I : ColIn B X),
    StagesInhab.HasLetters B.toPre ∧ I.Ok ∧ I.JetsIn := by sorry
