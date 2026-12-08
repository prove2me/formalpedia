-- Prove2me | solution 3 for Formalism.L2.FormalSeriesBounds.RowTiePLie.linAct_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:49:17.347183+00:00
-- url     : https://prove2.me/submissions/58654043-ada5-4953-8c58-2c2c71f900e0

import Definitions.hex_fa.hex_6e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjFBTop
import Definitions.hex_37.hex_2e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePSplitDef
import Definitions.hex_9a.hex_33.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjLie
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
open Formalism.L2.FormalSeriesBounds.RowTiePLie
open PartialDerivEval RowTiePE0 RowTiePProj RowTiePLSmall RowTiePSplit
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
theorem solution (φ : Pt C 1 dd) (v : Fin dd → C) : linAct φ v = Matrix.mulVec (linM φ) v := by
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
  | (try unfold linAct; try unfold Matrix.mulVec; try unfold linM; first | rfl | omega | ring | norm_num | simp_all | grind)
