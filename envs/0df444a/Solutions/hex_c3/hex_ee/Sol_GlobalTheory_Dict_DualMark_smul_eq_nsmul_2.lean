-- Prove2me | solution 2 for GlobalTheory.Dict.DualMark.smul_eq_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:11:29.830586+00:00
-- url     : https://prove2.me/submissions/c44744ab-cd63-483a-9208-eba4499499d0

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_3e.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ZeroNotAdmissibleOfRankPos
import Definitions.hex_f4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatch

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
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.DualMark
variable {R P A : Type} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup A] [Module R A]
namespace GlobalTheory.Dict.DualMark
theorem _root_.solution {I J : Ideal R} {m : ℕ} (h : J * I ≤ Ideal.span {(m : R)}) {a : R} (ha : a ∈ J) {x : P}
    (hx : x ∈ I • (⊤ : Submodule R P)) : ∃ z, a • x = m • z := by
  refine Submodule.smul_induction_on hx (fun b hb y _ => ?_) ?_
  · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (h (Ideal.mul_mem_mul ha hb))
    exact ⟨t • y, by rw [← mul_smul, ← ht, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul]⟩
  · rintro u v ⟨z, hz⟩ ⟨w, hw⟩
    exact ⟨z + w, by rw [smul_add, smul_add, hz, hw]⟩
end GlobalTheory.Dict.DualMark
