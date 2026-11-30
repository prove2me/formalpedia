-- Prove2me | solution 1 for GlobalTheory.Dict.CoverFourier.cong_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:29:53.403621+00:00
-- url     : https://prove2.me/submissions/2f644713-2744-48a9-abd0-8c080277be83

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_29.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatchStatement
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
import Definitions.hex_56.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CoverFourierCoeffEqFiniteFourierSum
import Theorems.hex_aa.hex_65.Thm_GlobalTheory_Dict_CoverFourier_coprime_mono
import Theorems.hex_4a.hex_30.Thm_GlobalTheory_Dict_CoverFourier_smul_mem_smul_of
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.CoverFourier
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r n : ℕ}
variable {X : Data E r}
namespace GlobalTheory.Dict.CoverFourier
theorem _root_.solution {D : SW.Level X} {L : Lt E r} (hL : L ∈ D.lats) {𝔞 : Ideal (𝓞 E)} (hle : D.𝔪 ≤ 𝔞)
    {u v : Fin r → E} {t : 𝓞 E} (ht : IsCoprime (Ideal.span {t}) 𝔞) (h : t • (u - v) ∈ 𝔞 • L) : Cong X 𝔞 u v := by
  obtain ⟨-, s, hs, h1, -⟩ := hL
  refine ⟨s * t, ?_, by rw [SemigroupAction.mul_smul]; exact smul_mem_smul_of (𝔞 := 𝔞) h1 h⟩
  rw [← Ideal.span_singleton_mul_span_singleton]
  exact (coprime_mono (Ideal.mul_le_left.trans hle) hs).mul_left ht
end GlobalTheory.Dict.CoverFourier
