-- Prove2me | solution 3 for GlobalTheory.SplitLift.proj_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:11:46.18649+00:00
-- url     : https://prove2.me/submissions/e8b07143-05bf-4f29-b1e1-16cabbceb2a3

import Mathlib
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.Aut IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitLift
open GlobalTheory.InertUmax
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L
theorem solution (s : SplitPlace L) (x : L) (a : AFplus L) : s.proj (x ⊗ₜ[L⁺] a) = s.i x * a s.v := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold s.proj; try unfold s.i; try unfold s.v; first | rfl | ring | abel | norm_num | simp_all | grind)
