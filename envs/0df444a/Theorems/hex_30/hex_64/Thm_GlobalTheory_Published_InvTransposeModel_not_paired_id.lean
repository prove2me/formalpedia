-- Prove2me | Theorems.hex_30.hex_64.Thm_GlobalTheory_Published_InvTransposeModel_not_paired_id
-- name    : GlobalTheory.Published.InvTransposeModel.not_paired_id
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:20:47.043728+00:00
-- url     : https://prove2.me/theorems/3064e9bd-f008-52cc-a3f2-4c0c65b9ba2d
-- title:
--   Inv Transpose Model: not paired id
-- statement:
--   The Inv Transpose Model construction uses the not paired id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/NotPairedId.lean#L61-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/NotPairedId.lean#L61-L72

import Mathlib
import Definitions.hex_d8.hex_d9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GelfandKazhdanDual_95b1c2ca7179b087
import Definitions.hex_a3.hex_59.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedPairLineIff
import Definitions.hex_01.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinGLMemOfPow
import Definitions.hex_c3.hex_f9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__NotPairedId_4a8da4550ff712ff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.ContraPair.Model
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.InvTransposeModel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.Published.InvTransposeModel.not_paired_id {s : ℂ} (hs : s ≠ 0) :
    ¬ Paired (line le_rfl (CuspRep.Model.absC E s)) (line le_rfl (CuspRep.Model.absC E s)) id := by sorry
