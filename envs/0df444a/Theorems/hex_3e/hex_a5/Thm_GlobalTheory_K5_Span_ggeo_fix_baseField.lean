-- Prove2me | Theorems.hex_3e.hex_a5.Thm_GlobalTheory_K5_Span_ggeo_fix_baseField
-- name    : GlobalTheory.K5.Span.ggeo_fix_baseField
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:45:14.943807+00:00
-- url     : https://prove2.me/theorems/3ea5dba1-85c0-4a2f-ad69-c335bcd715f9
-- title:
--   Span: ggeo fix base Field
-- statement:
--   The Span construction uses the ggeo fix base Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsQRootPolyOfFixedGeometricStabilizer.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsQRootPolyOfFixedGeometricStabilizer.lean#L18-L27

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_a5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsQRootPolyOfFixedGeometricStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial IntermediateField
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.Span
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.K5.Span.ggeo_fix_baseField {g : Gal p Ω} (hg : g ∈ Ggeo p Ω) {x : Ω} (hx : x ∈ baseField p Ω) :
    g x = x := by sorry
