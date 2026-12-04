-- Prove2me | solution 1 for GlobalTheory.NatAtStd.al_neg_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:46:16.432757+00:00
-- url     : https://prove2.me/submissions/4e7bf927-46e8-4ba7-8412-b4a383068cc5

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_70.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedFamilyStandardLatticesEqBaseVector
import Theorems.hex_8a.hex_65.Thm_GlobalTheory_NatAtStd_Hf_neg_left
import Theorems.hex_1b.hex_51.Thm_GlobalTheory_NatAtStd_Hf_neg_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.NatAtStd
variable (D : D7) (T : TaylorLogMetric.Tor D) {N N' : ℕ}
theorem solution (x : TaylorLogMetric.VC D N N') : TaylorLogMetric.al D T (-x) * TaylorLogMetric.al D T x = 1 := by
  unfold TaylorLogMetric.al
  rw [Hf_neg_left, Hf_neg_right, neg_neg, ← mul_zpow]
  simp
