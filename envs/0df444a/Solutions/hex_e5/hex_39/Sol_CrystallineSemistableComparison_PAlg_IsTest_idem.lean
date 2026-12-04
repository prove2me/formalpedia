-- Prove2me | solution 1 for CrystallineSemistableComparison.PAlg.IsTest.idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:22:15.265455+00:00
-- url     : https://prove2.me/submissions/4101e46b-4ad9-4b7d-98e6-f8c126be3f64

import Mathlib
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Theorems.hex_28.hex_c0.Thm_CrystallineSemistableComparison_PAlg_IsTest_intClosed
import Theorems.hex_b6.hex_c6.Thm_CrystallineSemistableComparison_PAlg_algebraMap_Ug_injective
import Theorems.hex_af.hex_07.Thm_CrystallineSemistableComparison_RL_idem_au
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
variable {A}
namespace CrystallineSemistableComparison.PAlg
namespace IsTest
theorem _root_.solution (h : A.IsTest) (e : A.Ug) (he : IsIdempotentElem e) :
    ∃! e₀ : A.A, IsIdempotentElem e₀ ∧ algebraMap A.U A.Ug (A.sharp e₀) = e := by
  obtain ⟨y, rfl⟩ := h.intClosed e ⟨Polynomial.X ^ 2 - Polynomial.X, Polynomial.monic_X_pow_sub (Polynomial.degree_X_le.trans_lt (by decide)), by
    simp [pow_two, he.eq]⟩
  have hy : IsIdempotentElem y := A.algebraMap_Ug_injective (by rw [map_mul, he.eq])
  obtain ⟨e₀, h₀, hu⟩ := RL.idem_au A y hy
  exact ⟨e₀, ⟨h₀.1, by rw [h₀.2]⟩, fun e₁ h₁ => hu e₁ ⟨h₁.1, A.algebraMap_Ug_injective h₁.2⟩⟩
end IsTest
end CrystallineSemistableComparison.PAlg
