-- Prove2me | Theorems.hex_0a.hex_9f.Thm_GlobalTheory_DepthZeroJac_step
-- name    : GlobalTheory.DepthZeroJac.step
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:06:04.60899+00:00
-- url     : https://prove2.me/theorems/0a9f7b06-6930-5144-98d9-c81efbac5ffc
-- title:
--   Depth Zero Jac: step
-- statement:
--   The Depth Zero Jac construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ApplyMemTwKerOfNormalizer.lean#L600-L667
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ApplyMemTwKerOfNormalizer.lean#L600-L667

import Mathlib
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_95.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixRegular
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_0c.hex_dc.Thm_GlobalTheory_OppRad_step
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DepthZeroJac
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.StepData GlobalTheory.IwahoriInj ValuativeRel Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n s : ℕ} {d : Fin s → ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {e : (Σ a, Fin (d a)) ≃ Fin n} {π : Representation ℂ (GL (Fin n) k) V} {c : k} {hc : c ≠ 0}
  (hc1 : Deep 1 c) (hc2 : Deep (-1) c⁻¹)
include hc1 hc2

theorem GlobalTheory.DepthZeroJac.step {T : Finset (Fin s)} (hT : ∀ a b : Fin s, a ≤ b → b ∈ T → a ∈ T) {C : Fin s → ℕ}
    (hC : ∀ a ∈ T, ∀ b ∉ T, C b ≤ C a) (ih : Claim e π hc C) : Claim e π hc (fun a => C a + ind T a) := by sorry
