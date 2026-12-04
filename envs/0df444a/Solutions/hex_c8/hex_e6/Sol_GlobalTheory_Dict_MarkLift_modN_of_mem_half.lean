-- Prove2me | solution 1 for GlobalTheory.Dict.MarkLift.modN_of_mem_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:26:40.820769+00:00
-- url     : https://prove2.me/submissions/1bbf0d42-868b-49f4-95d0-1bf6a0b13c28

import Mathlib
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_8e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnFibLift
import Definitions.hex_0f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsLevMoveOfFrOver
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_68.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrMoveTransfer
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_e2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLiftMarked
import Theorems.hex_32.hex_63.Thm_GlobalTheory_Dict_MarkLift_smul_mem_nsmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.Dict GlobalTheory.ClsVal
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.MarkLift
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {r : ℕ}
namespace GlobalTheory.Dict.MarkLift
theorem _root_.solution (l : Geo.Tor.Level H) {s : 𝓞 E} (hs : s ∈ l.Mb) {N : Type} [AddCommGroup N]
    [Module (𝓞 E) N] {P : Submodule (𝓞 E) N} {a : N} (ha : a ∈ Mfr l • P) : ∃ b ∈ P, s • a = l.M • b := by
  refine Submodule.smul_induction_on ha (fun t ht x hx => ?_) ?_
  · obtain ⟨b, hb⟩ := smul_mem_nsmul l hs ht x
    exact ⟨_, P.smul_mem b hx, by rw [smul_smul, hb]⟩
  · rintro x y ⟨b, h, hb⟩ ⟨b', h', hb'⟩
    exact ⟨b + b', P.add_mem h h', by rw [smul_add, smul_add, hb, hb']⟩
end GlobalTheory.Dict.MarkLift
