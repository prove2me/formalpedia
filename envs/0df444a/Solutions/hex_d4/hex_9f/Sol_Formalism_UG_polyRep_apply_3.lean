-- Prove2me | solution 3 for Formalism.UG.polyRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:42:39.333426+00:00
-- url     : https://prove2.me/submissions/9aff03d0-2015-4ad5-b658-201cfb877b6f

import Definitions.hex_9f.hex_d9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Actions
import Definitions.hex_85.hex_95.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LinSubstIsHomogeneous
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_a0.hex_b6.Def_Formalism_SatakeDualWeyl_NablaRepApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct
open Formalism Formalism.UG
theorem solution (O : Type) [CommRing O] (n : Type) [Fintype n] [DecidableEq n]
    (g : GL n O) : polyRep O n g = (polyAct O n g).toLinearMap := by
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
  | (try unfold polyRep; try unfold polyAct; try unfold toLinearMap; first | rfl | simp_all | ring | omega | grind | aesop)
