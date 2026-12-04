-- Prove2me | Theorems.hex_36.hex_45.Thm_P2M_GlobalTheory_PMon_Model_actdR___44fd6ca31279
-- name    : P2M_GlobalTheory_PMon_Model_actdR___44fd6ca31279
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:51:06.095646+00:00
-- url     : https://prove2.me/theorems/364555ac-98e6-5388-ad1e-150fa29cb742
-- title:
--   P2 M Global Theory PMon Model actd R   44fd6ca31279: P2 M Global Theory PMon Model actd R   44fd6ca31279
-- statement:
--   The P2 M Global Theory PMon Model actd R   44fd6ca31279 construction uses the P2 M Global Theory PMon Model actd R   44fd6ca31279 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/PotentiallySemistableCyclotomicSum.lean#L100-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/PotentiallySemistableCyclotomicSum.lean#L100-L103

import Mathlib
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmSt
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Definitions.hex_99.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PotentiallySemistableCyclotomicSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Model
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {n : Type} [Fintype n] [DecidableEq n]

theorem P2M_GlobalTheory_PMon_Model_actdR___44fd6ca31279 (g : GQ l) (b : P.R.B) : P.actQdR g (P.ιB b) = P.ιB (P.actQ g b) := by sorry

alias «GlobalTheory».«PMon».«Model».«actdR_ι» := P2M_GlobalTheory_PMon_Model_actdR___44fd6ca31279
