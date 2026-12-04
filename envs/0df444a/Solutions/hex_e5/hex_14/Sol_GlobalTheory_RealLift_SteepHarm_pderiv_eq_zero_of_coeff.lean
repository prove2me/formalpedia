-- Prove2me | solution 1 for GlobalTheory.RealLift.SteepHarm.pderiv_eq_zero_of_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:38:40.192141+00:00
-- url     : https://prove2.me/submissions/8bbe01a1-3f3e-424d-8250-09439116d325

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_00.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicHomogeneousOfKType
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_2c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLtAddRoot
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.SteepHarm
namespace GlobalTheory.RealLift.SteepHarm
theorem _root_.solution {σ : Type} [DecidableEq σ] (f : MvPolynomial σ ℂ) (v : σ)
    (h : ∀ α, coeff α f ≠ 0 → α v = 0) : pderiv v f = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hv
  rw [mem_vars] at hv
  obtain ⟨α, hα, hαv⟩ := hv
  exact (Finsupp.mem_support_iff.1 hαv) (h α (mem_support_iff.1 hα))
end GlobalTheory.RealLift.SteepHarm
