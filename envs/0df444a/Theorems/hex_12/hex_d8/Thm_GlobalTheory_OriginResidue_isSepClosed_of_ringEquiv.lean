-- Prove2me | Theorems.hex_12.hex_d8.Thm_GlobalTheory_OriginResidue_isSepClosed_of_ringEquiv
-- name    : GlobalTheory.OriginResidue.isSepClosed_of_ringEquiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:50:27.673428+00:00
-- url     : https://prove2.me/theorems/12d8b105-ff93-453e-a5b5-fd8d9f4bddb6
-- title:
--   Origin Residue: is Sep Closed of ring Equiv
-- statement:
--   The Origin Residue construction uses the is Sep Closed of ring Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSubMemMaximalIdealEtaleOverOrigin.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSubMemMaximalIdealEtaleOverOrigin.lean#L10-L15

import Mathlib
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_e5.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalStageTensorPolynomialOrigin
import Definitions.hex_5c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubMemMaximalIdealEtaleOverOrigin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.OriginResidue

theorem GlobalTheory.OriginResidue.isSepClosed_of_ringEquiv {K L : Type} [Field K] [Field L] (e : K ≃+* L) [IsSepClosed K] :
    IsSepClosed L := by sorry
