-- Prove2me | solution 1 for GlobalTheory.RankTwoCount.lineRel_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:54:45.340684+00:00
-- url     : https://prove2.me/submissions/8fdafc88-6268-4c1a-a4f5-ea05dcc23576

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_3c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassNumberLeMinkowskiCount
import Definitions.hex_60.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootDiscrGeThreeHalvesOfIsTotallyComplexStatement
import Definitions.hex_c3.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnimodularPlaneSplitAlongVectorStatement
import Definitions.hex_25.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardUnimodularGluingsTwoLinesLeStatement
import Definitions.hex_ff.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NcardRealGeneratedIdealsLeStatement
import Definitions.hex_e9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsShortVectorUnimodularHermitianLatticeRankTStatement
import Definitions.hex_44.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardRankOneHermitianLatticeClassesLeStatement
import Definitions.hex_00.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RankTwoDefiniteUnimodularHermitianClassBound
import Theorems.hex_a2.hex_e2.Thm_GlobalTheory_RankTwoCount_lineRel_equivalence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.RankTwoCount
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace GlobalTheory.RankTwoCount
theorem _root_.solution {p : E × Submodule (𝓞 E) E → Prop} (Y : {X // p X}) :
    LineRel (Quot.out (Quot.mk (fun X Y : {X // p X} => LineRel X.1 Y.1) Y)).1 Y.1 := by
  have he : Equivalence (fun X Y : {X // p X} => LineRel X.1 Y.1) :=
    ⟨fun X => lineRel_equivalence.refl _, fun h => lineRel_equivalence.symm h,
      fun h k => lineRel_equivalence.trans h k⟩
  exact he.eqvGen_iff.1 (Quot.eqvGen_exact (Quot.out_eq _))
end GlobalTheory.RankTwoCount
