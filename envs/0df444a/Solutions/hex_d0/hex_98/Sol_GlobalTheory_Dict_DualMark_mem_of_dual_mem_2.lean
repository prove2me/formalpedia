-- Prove2me | solution 2 for GlobalTheory.Dict.DualMark.mem_of_dual_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:15:41.598888+00:00
-- url     : https://prove2.me/submissions/ad43124e-f09e-4e15-a2ef-3a22ebadf29c

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_3e.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ZeroNotAdmissibleOfRankPos
import Definitions.hex_f4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatch
import Theorems.hex_f4.hex_87.Thm_GlobalTheory_Dict_DualMark_map_mem
import Theorems.hex_ac.hex_66.Thm_GlobalTheory_Dict_DualMark_dvd_of_mem
import Theorems.hex_b2.hex_a2.Thm_GlobalTheory_Dict_DualMark_mem_of_dvd
import Theorems.hex_74.hex_4a.Thm_GlobalTheory_LevelPairing_mem_of_dvd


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
variable {s : R →+* R} {I J : Ideal R} {m : ℕ} {c : R} {B : LinearMap.BilinForm ℤ P} {C : LinearMap.BilinForm ℤ A}
namespace GlobalTheory.Dict.DualMark
theorem _root_.solution (hIJ : J * I ≤ Ideal.span {(m : R)}) (hm : m ≠ 0) (hmI : (m : R) ∈ I)
    (hss : ∀ a, s (s a) = a) (hs : ∀ a ∈ I, s a ∈ J) (hs' : ∀ a ∈ J, s a ∈ I) (hc : c ∈ I) (hc1 : c - 1 ∈ J)
    (hC : Function.Bijective C) (aB : ∀ (a : R) x y, B (a • x) y = B x (s a • y))
    (aC : ∀ (a : R) x y, C (a • x) y = C x (s a • y)) {mk δ : A →ₗ[R] P} {k : ℤ} (hk : IsCoprime (m : ℤ) k)
    (h : ∀ x, ∀ a ∈ I • (⊤ : Submodule R A), (m : ℤ) ∣ k * C x a + B (δ x) (mk a)) {x : A}
    (hx : δ x ∈ I • (⊤ : Submodule R P)) : x ∈ I • (⊤ : Submodule R A) :=
  mem_of_dvd hm hmI hss hs' hc hc1 hC aC fun a ha => hk.dvd_of_dvd_mul_left
    ((dvd_add_left (dvd_of_mem hIJ hs aB hx (map_mem mk ha))).1 (h x a ha))
end GlobalTheory.Dict.DualMark
