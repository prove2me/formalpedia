-- Prove2me | Theorems.hex_0c.hex_d2.Thm_GlobalTheory_PrincDvr_exists_cDvr_localHom
-- name    : GlobalTheory.PrincDvr.exists_cDvr_localHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:32:09.669971+00:00
-- url     : https://prove2.me/theorems/0cd2790c-77ce-5749-803d-b060a5909f61
-- title:
--   Princ Dvr: exists c Dvr local Hom
-- statement:
--   The Princ Dvr construction uses the exists c Dvr local Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalHomCompleteDVRPrincipalMaximalIdeal.lean#L63-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalHomCompleteDVRPrincipalMaximalIdeal.lean#L63-L125

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_51.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompleteDvrInjectiveLocal
import Definitions.hex_cb.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalHomCompleteDVRPrincipalMaximalIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PrincDvr
variable {B : Type} [CommRing B] [IsLocalRing B] {ϖ : B}

theorem GlobalTheory.PrincDvr.exists_cDvr_localHom : ∀ (B : Type) [CommRing B] [IsLocalRing B] (ϖ : B), maximalIdeal B = Ideal.span {ϖ} →
    ϖ ∈ nonZeroDivisors B → CharZero (ResidueField B) → ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W)
    (_ : IsLocalRing W) (h : B →+* W), GlobalTheory.LN.CDvr W ∧ IsLocalHom h ∧ h ϖ ≠ 0 := by sorry
