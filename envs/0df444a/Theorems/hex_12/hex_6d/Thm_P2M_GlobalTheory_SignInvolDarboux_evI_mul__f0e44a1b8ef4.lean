-- Prove2me | Theorems.hex_12.hex_6d.Thm_P2M_GlobalTheory_SignInvolDarboux_evI_mul__f0e44a1b8ef4
-- name    : P2M_GlobalTheory_SignInvolDarboux_evI_mul__f0e44a1b8ef4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:57:30.913587+00:00
-- url     : https://prove2.me/theorems/126d9221-f270-569b-92ec-96ea0eb3b2d9
-- title:
--   P2 M Global Theory Sign Invol Darboux ev I mul  f0e44a1b8ef4: P2 M Global Theory Sign Invol Darboux ev I mul  f0e44a1b8ef4
-- statement:
--   The P2 M Global Theory Sign Invol Darboux ev I mul  f0e44a1b8ef4 construction uses the P2 M Global Theory Sign Invol Darboux ev I mul  f0e44a1b8ef4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsDarbouxComplexStructureTwoInvolutions.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsDarbouxComplexStructureTwoInvolutions.lean#L23-L26

import Mathlib
import Definitions.hex_6f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPairApply
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_a3.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueArchimedeanMatrixAdeleExtensionOfComStatement
import Definitions.hex_50.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealScalarArchimedeanAdeleSmulMatrixRealPlaceStatement
import Definitions.hex_f8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDarbouxComplexStructureTwoInvolutions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.VacLn
open GlobalTheory GlobalTheory.SignInvolDarboux
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem P2M_GlobalTheory_SignInvolDarboux_evI_mul__f0e44a1b8ef4 (a b : AF F) : evI F (a * b) = evI F a * evI F b := by sorry

alias «GlobalTheory».«SignInvolDarboux».«evI_mul'» := P2M_GlobalTheory_SignInvolDarboux_evI_mul__f0e44a1b8ef4
