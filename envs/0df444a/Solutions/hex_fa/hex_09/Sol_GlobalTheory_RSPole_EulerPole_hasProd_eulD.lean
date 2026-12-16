-- Prove2me | solution 1 for GlobalTheory.RSPole.EulerPole.hasProd_eulD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:47:10.767181+00:00
-- url     : https://prove2.me/submissions/aebe1030-6472-4091-911c-aa6779697f37

import Mathlib
import Definitions.hex_b7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurDir
import Definitions.hex_e8.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MultisetProdMapProductEqProdProd
import Definitions.hex_55.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasProdLocalRankinSelbergFactorSelfOfEulerProduc
import Theorems.hex_88.hex_bb.Thm_GlobalTheory_RSPole_EulerPole_one_le_schurDir
import Theorems.hex_3e.hex_e6.Thm_GlobalTheory_RSPole_EulerPole_hasProd_toReal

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
namespace GlobalTheory.RSPole.EulerPole
theorem _root_.solution (x : ℝ) (h : eulD q a x ≠ ⊤) :
    HasProd (fun w => (schurDir (q w) (a w) x).toReal) (eulD q a x).toReal :=
  hasProd_toReal (fun w => schurDir (q w) (a w) x) (fun w => one_le_schurDir _ _ _) h
end GlobalTheory.RSPole.EulerPole
