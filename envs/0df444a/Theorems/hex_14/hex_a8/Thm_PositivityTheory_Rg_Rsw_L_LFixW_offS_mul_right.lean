-- Prove2me | Theorems.hex_14.hex_a8.Thm_PositivityTheory_Rg_Rsw_L_LFixW_offS_mul_right
-- name    : PositivityTheory.Rg.Rsw.L.LFixW.offS_mul_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:55:32.346899+00:00
-- url     : https://prove2.me/theorems/14a8a0ac-16b6-59e3-bb76-9368d66b51df
-- title:
--   LFix W: off S mul right
-- statement:
--   The LFix W construction uses the off S mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LFixWD.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LFixWD.lean#L81-L83

import Definitions.hex_6b.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixW_C
import Definitions.hex_b8.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixWD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open scoped Matrix TensorProduct
open IsDedekindDomain NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.AdelicU
  GlobalTheory.MixModel GlobalTheory.StdUnn Filter
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LFixW
variable {D : D7}
variable {S : Finset (Pl D)}

theorem PositivityTheory.Rg.Rsw.L.LFixW.offS_mul_right {a b c : ℕ} {x : Mx D a b} {y : Mx D b c} (hx : ∀ i j, OffS S (x i j)) (hy : ∀ i j, IntS S (y i j))
    (i : Fin a) (j : Fin c) : OffS S ((x * y) i j) := by sorry
