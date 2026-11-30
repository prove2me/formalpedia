-- Prove2me | Theorems.hex_2a.hex_c1.Thm_GlobalTheory_FontCmp_fontaineFormalismTensor_equiv
-- name    : GlobalTheory.FontCmp.fontaineFormalismTensor_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T04:32:50.404249+00:00
-- url     : https://prove2.me/theorems/2ac1759f-d4d9-4a51-a280-d8193fab56b5
-- title:
--   Font Cmp: fontaine Formalism Tensor equiv
-- statement:
--   The Font Cmp construction uses the fontaine Formalism Tensor equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FontaineFormalismTensorEquiv.lean#L671-L676
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FontaineFormalismTensorEquiv.lean#L671-L676

import Mathlib
import Definitions.hex_c9.hex_cd.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TensorMultiplication
import Definitions.hex_e9.hex_0e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CrystallineSubrepresentation
import Definitions.hex_63.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismTensorEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FontCmp
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module TensorProduct GlobalTheory.IndefiniteRowSideFullHecke
variable (l : ℕ) [Fact l.Prime] (P : LocPrime l)

theorem GlobalTheory.FontCmp.fontaineFormalismTensor_equiv :
    CrystallineSubrepresentation.FontaineFormalismTensor l P ↔ TensorMultiplication.FontaineFormalism l P := by sorry
