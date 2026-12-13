-- Prove2me | solution 2 for DedekindZeta.Theta.gaussVSchwartz_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:51.7655+00:00
-- url     : https://prove2.me/submissions/7dc96d32-bd58-4dde-b72b-70616273d74f

import Mathlib
import Definitions.hex_09.hex_26.Def_DedekindZeta_PoissonSummation
import Definitions.hex_18.hex_7e.Def_DedekindZeta_Theta
set_option autoImplicit true
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped Real nonZeroDivisors Classical FourierTransform RealInnerProductSpace ContDiff
open DedekindZeta DedekindZeta.Theta
variable (K : Type*) [Field K] [NumberField K]
noncomputable section
theorem solution (v : minkowskiSpace K) :
    gaussVSchwartz K v = gaussV K v := by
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
  | (try unfold gaussVSchwartz; try unfold gaussV; first | rfl | simp_all | ring | omega | grind | aesop)
