-- Prove2me | Theorems.hex_29.hex_b0.Thm_GlobalTheory_EtC_GmStep_cechDiag_spec
-- name    : GlobalTheory.EtC.GmStep.cechDiag_spec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T11:35:45.774158+00:00
-- url     : https://prove2.me/theorems/29b0d189-b59a-5df1-9119-3b78c9daa16d
-- title:
--   Gm Step: cech Diag spec
-- statement:
--   The Gm Step construction uses the cech Diag spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCechNerveDiagonalIsoZeroOverBase.lean#L35-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCechNerveDiagonalIsoZeroOverBase.lean#L35-L46

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_2a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechNerveDiagonalIsoZeroOverBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC GlobalTheory.EtC.GmStep
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GmStep

theorem GlobalTheory.EtC.GmStep.cechDiag_spec {Y X : Scheme.{0}} (f : Y ⟶ X) :
    ∃ Δ : sch.obj Y ⟶ cech f, IsIso (Δ.app (op ⦋0⦌)) ∧ Δ ≫ cechAug f = sch.map f := by sorry
