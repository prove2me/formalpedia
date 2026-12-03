-- Prove2me | solution 1 for GlobalTheory.T.exists_cechNerve_diagonal_iso_zero_over_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T23:46:10.573416+00:00
-- url     : https://prove2.me/submissions/a58cb6aa-7816-40d1-8014-8db44fe903a3

import Mathlib
import Definitions.hex_2a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechNerveDiagonalIsoZeroOverBase
import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_35.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechNerveDiagonalIsoZeroOverBaseStatement
import Theorems.hex_29.hex_b0.Thm_GlobalTheory_EtC_GmStep_cechDiag_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC GlobalTheory.EtC.GmStep
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Y X : Scheme.{0}} (f : Y ⟶ X), ∃ Δ : sch.obj Y ⟶ cech f, IsIso (Δ.app (op ⦋0⦌)) ∧ Δ ≫ cechAug f = sch.map f := by
  first | (exact @GlobalTheory.EtC.GmStep.cechDiag_spec) | (exact GlobalTheory.EtC.GmStep.cechDiag_spec) | (intros; apply GlobalTheory.EtC.GmStep.cechDiag_spec  <;> assumption)
end _root_.GlobalTheory.T
