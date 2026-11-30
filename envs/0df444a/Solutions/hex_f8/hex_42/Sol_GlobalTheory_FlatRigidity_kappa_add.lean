-- Prove2me | solution 1 for GlobalTheory.FlatRigidity.kappa_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:21:30.944247+00:00
-- url     : https://prove2.me/submissions/80518ebd-fd35-4fbc-b75c-7261ffc4819d

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_05.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveClosedOneFormStatement
import Definitions.hex_6c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicIsRealPartHolomorphicStatement
import Definitions.hex_a5.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplyConnectedCoverStatement
import Definitions.hex_90.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricTranslationInvariantStatement
import Definitions.hex_43.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricChernFlatAltBis
import Definitions.hex_fd.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcSubOfContDiffOnStatement
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCharacterEqExpRiemannFormStatement
import Definitions.hex_3c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapRigidity
import Theorems.hex_7e.hex_4e.Thm_GlobalTheory_FlatRigidity_transl_transl
import Theorems.hex_4d.hex_8e.Thm_GlobalTheory_FlatRigidity_transl_mem
import Theorems.hex_f0.hex_c4.Thm_GlobalTheory_PrimLift_Etale_proj_mk
import Theorems.hex_04.hex_47.Thm_GlobalTheory_PrimLift_Etale_val_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PrimLift.Etale.proj_mk
attribute [local simp] GlobalTheory.PrimLift.Etale.val_mk



set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatRigidity
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.FlatRigidity
theorem _root_.solution {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {M : Submodule ℤ (Fl g)}
    {j : Fl g → Pt E g → ℂ} {φ : Pt E g → ℂ} {κ : Fl g → ℂ} (hj : IsFactor B τ M j)
    (hi : IsBundleIso B τ M j (fun l P => κ l * thF τ l P) φ) {l l' : Fl g} (hl : l ∈ M)
    (hl' : l' ∈ M) {P : Pt E g} (hP : P ∈ cov B g) :
    κ (l + l') * thF τ (l + l') P = κ l * κ l' * (thF τ l (transl τ l' P) * thF τ l' P) := by
  have e1 := hi.2.2 (l + l') (M.add_mem hl hl') P hP
  have e2 := hj.2 l hl l' hl' P hP
  have e3 := hi.2.2 l hl (transl τ l' P) (transl_mem τ l' hP)
  have e4 := hi.2.2 l' hl' P hP
  simp only at e1 e3 e4
  rw [transl_transl] at e3
  have hφ := hi.2.1 P hP
  apply mul_right_cancel₀ hφ
  rw [← e1, e2]
  linear_combination j l' P * e3 + κ l * thF τ l (transl τ l' P) * e4
end GlobalTheory.FlatRigidity
