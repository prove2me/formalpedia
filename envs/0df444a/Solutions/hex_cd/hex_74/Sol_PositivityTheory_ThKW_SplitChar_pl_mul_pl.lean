-- Prove2me | solution 1 for PositivityTheory.ThKW.SplitChar.pl_mul_pl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:17:32.662651+00:00
-- url     : https://prove2.me/submissions/68adbd7d-4812-4cd8-98d3-0f9afba80e19

import Mathlib
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Definitions.hex_44.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSplitAt
import Definitions.hex_1f.hex_57.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ImportsMore
import Definitions.hex_71.hex_d5.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ExistsSplitAt
import Theorems.hex_56.hex_0f.Thm_PositivityTheory_ThKW_SplitChar_afext
import Theorems.hex_37.hex_55.Thm_GlobalTheory_LatVac_evalV_singleV_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.SplitChar
open Filter Topology
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF
open GlobalTheory.UnRep GlobalTheory.SplitCharTrivial GlobalTheory.SplitIdem
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.ThKW.SplitChar
theorem _root_.solution {v v' : HeightOneSpectrum (𝓞 F)} (h : v ≠ v') : pl E v * pl E v' = 0 := by
  have : singleV F v 1 * singleV F v' 1 = 0 := afext fun w => by
    rw [map_mul, map_zero]
    by_cases hw : w = v
    · subst hw; rw [evalV_singleV_ne _ v' _ h, mul_zero]
    · rw [evalV_singleV_ne _ v _ hw, zero_mul]
  rw [← map_mul, this, map_zero]
end PositivityTheory.ThKW.SplitChar
