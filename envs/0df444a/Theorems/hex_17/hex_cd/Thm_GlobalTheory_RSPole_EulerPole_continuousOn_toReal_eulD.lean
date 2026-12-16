-- Prove2me | Theorems.hex_17.hex_cd.Thm_GlobalTheory_RSPole_EulerPole_continuousOn_toReal_eulD
-- name    : GlobalTheory.RSPole.EulerPole.continuousOn_toReal_eulD
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:39:03.717456+00:00
-- url     : https://prove2.me/theorems/17cdbcad-03a1-504c-bc18-840345c05a2d
-- title:
--   Euler Pole: continuous On to Real eul D
-- statement:
--   The Euler Pole construction uses the continuous On to Real eul D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasProdLocalRankinSelbergFactorSelfOfEulerProduc.lean#L159-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasProdLocalRankinSelbergFactorSelfOfEulerProduc.lean#L159-L173

import Mathlib
import Definitions.hex_b7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurDir
import Definitions.hex_e8.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MultisetProdMapProductEqProdProd
import Definitions.hex_55.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasProdLocalRankinSelbergFactorSelfOfEulerProduc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.JSW
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.RSPole GlobalTheory.RSPole.EulerPole
open Filter Topology GlobalTheory.RSPole Set
variable {I : Type} (q : I → ℕ) {n : ℕ} (a : I → Fin n → ℂ)

theorem GlobalTheory.RSPole.EulerPole.continuousOn_toReal_eulD (hq : ∀ w, 1 ≤ q w) (x₀ : ℝ) (hall : ∀ x, x₀ ≤ x → eulD q a x ≠ ⊤) :
    ContinuousOn (fun x => (eulD q a x).toReal) (Ici x₀) := by sorry
