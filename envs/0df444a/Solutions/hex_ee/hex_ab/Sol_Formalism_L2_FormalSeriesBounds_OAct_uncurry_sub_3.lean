-- Prove2me | solution 3 for Formalism.L2.FormalSeriesBounds.OAct.uncurry_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:46:06.868825+00:00
-- url     : https://prove2.me/submissions/d3d929c9-0929-4593-998f-62db715853c1

import Definitions.hex_77.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSg
import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_05.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.OAct
open PartialDerivEval LogEx OActLog OActSg
variable {C : Type} [Field C]
variable {dd : ℕ}
theorem solution (f g : PS C 1 dd) : un1 (f - g) = un1 f - un1 g := by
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
  | (try unfold un1; first | rfl | ring | abel | norm_num | simp_all | grind)
