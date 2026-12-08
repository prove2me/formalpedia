-- Prove2me | solution 3 for GlobalTheory.NormLevelCompare.uK_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:44:53.414496+00:00
-- url     : https://prove2.me/submissions/e9020775-a50d-4633-9eec-ec789b732a02

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable (e : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af ≃ₐ[ℚ] IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Af)
  (he : ∀ a, e a ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.zHat ↔ a ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.Zhat)
variable {K : Type} [Field K] [NumberField K]
theorem solution (s : (IndefiniteRowSideFullHecke.IdeleNormTraceForm.Adelic K)ˣ) :
    (uK e K s : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Af ⊗[ℚ] K) = tr e K s := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Af; first | rfl | simp_all | ring | omega | grind | aesop)
