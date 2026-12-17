-- Prove2me | solution 1 for GlobalTheory.T.flag_height_of_hh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:50:16.270614+00:00
-- url     : https://prove2.me/submissions/dc2ec638-7b92-4007-ae2a-96a994c16b82

import Mathlib
import Definitions.hex_cd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagHeightOfHh
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_f4.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagHeightOfHhStatement
import Theorems.hex_53.hex_9c.Thm_GlobalTheory_FlagHtObj_flagHt_obj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → ∀ (ι : Type) [Fintype ι] (N : ℕ), GlobalTheory.FlagZ.HasHh ι N ∧ ∀ hh, GlobalTheory.FlagZ.IsHh ι N hh → FlagHt ι N hh := by
  first | exact @GlobalTheory.FlagHtObj.flagHt_obj | exact GlobalTheory.FlagHtObj.flagHt_obj | (intros; apply GlobalTheory.FlagHtObj.flagHt_obj <;> assumption)
end _root_.GlobalTheory.T
