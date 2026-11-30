-- Prove2me | Theorems.hex_29.hex_24.Thm_P2M_GlobalTheory_Shin_HcAssoc_hc_eq__f863e2962258
-- name    : P2M_GlobalTheory_Shin_HcAssoc_hc_eq__f863e2962258
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:30:45.844856+00:00
-- url     : https://prove2.me/theorems/292474c5-238b-4786-950b-5d6c911df1e3
-- title:
--   P2 M Global Theory Shin Hc Assoc hc eq  f863e2962258: P2 M Global Theory Shin Hc Assoc hc eq  f863e2962258
-- statement:
--   The P2 M Global Theory Shin Hc Assoc hc eq  f863e2962258 construction uses the P2 M Global Theory Shin Hc Assoc hc eq  f863e2962258 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLAssoc.lean#L81-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLAssoc.lean#L81-L84

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLAssoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.HcAssoc
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
variable {F : Type} [Field F]

theorem P2M_GlobalTheory_Shin_HcAssoc_hc_eq__f863e2962258 [Fintype F] (a b : ℕ) (α : GL (Fin a) F → ℂ) (β : GL (Fin b) F → ℂ) (n : ℕ) (x : GL (Fin n) F) :
    hc a b α β n x = (Nat.card {p : GL (Fin n) F // InPar a p} : ℂ)⁻¹ *
      ∑ y : GL (Fin n) F, blk0 a b α β n (y⁻¹ * x * y) := by sorry

alias «GlobalTheory».«Shin».«HcAssoc».«hc_eq'» := P2M_GlobalTheory_Shin_HcAssoc_hc_eq__f863e2962258
