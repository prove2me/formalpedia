-- Prove2me | solution 3 for LateralTheory.E.LocFormPf.res_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:17:26.363671+00:00
-- url     : https://prove2.me/submissions/4fe13a81-6be1-41a2-a92d-ec8ee4c069c4

import Definitions.hex_1c.hex_97.Def_Development_EtaleCohomology_EtaleSheaves_LCSurjPf
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Definitions.hex_0d.hex_19.Def_Development_EtaleCohomology_EtaleSheaves_LocFormPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
open LateralTheory LateralTheory.E LateralTheory.E.LocFormPf
theorem solution {q : ℕ} (i : ℤ) {W V : Scheme.{0}} (k : W ⟶ V) (x y : Sec (tw q i) V) :
    Sec.res k (x + y) = Sec.res k x + Sec.res k y := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Sec.res; first | rfl | omega | ring | norm_num | simp_all | grind)
