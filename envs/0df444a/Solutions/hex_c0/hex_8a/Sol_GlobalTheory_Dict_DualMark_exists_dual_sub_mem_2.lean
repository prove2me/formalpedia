-- Prove2me | solution 2 for GlobalTheory.Dict.DualMark.exists_dual_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T14:34:00.390052+00:00
-- url     : https://prove2.me/submissions/67b93335-2cc0-42cd-b104-971dbc0b82db

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_3e.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ZeroNotAdmissibleOfRankPos
import Definitions.hex_f4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatch
import Theorems.hex_1f.hex_ec.Thm_GlobalTheory_Dict_DualMark_exists_adj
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
theorem _root_.solution (hm : m ≠ 0) (hmI : (m : R) ∈ I)
    (hss : ∀ a, s (s a) = a) (hs' : ∀ a ∈ J, s a ∈ I) (hc : c ∈ I) (hc1 : c - 1 ∈ J)
    (hB : Function.Bijective B) (hC : Function.Bijective C) (aB : ∀ (a : R) x y, B (a • x) y = B x (s a • y))
    (aC : ∀ (a : R) x y, C (a • x) y = C x (s a • y)) {mk δ : A →ₗ[R] P} {k : ℤ} (hk : IsCoprime (m : ℤ) k)
    (surj : ∀ v ∈ I • (⊤ : Submodule R P), ∃ a ∈ I • (⊤ : Submodule R A), ∃ u, v = mk a + m • u)
    (h : ∀ x, ∀ a ∈ I • (⊤ : Submodule R A), (m : ℤ) ∣ k * C x a + B (δ x) (mk a)) (v : P) :
    ∃ x, v - δ x ∈ I • (⊤ : Submodule R P) := by
  obtain ⟨g, hg⟩ := exists_adj hC aC aB mk
  obtain ⟨p, q, hpq⟩ := hk
  refine ⟨(-q) • g v, mem_of_dvd hm hmI hss hs' hc hc1 hB aB fun y hy => ?_⟩
  obtain ⟨a, ha, u, rfl⟩ := surj y hy
  obtain ⟨t, ht⟩ := h ((-q) • g v) a ha
  rw [map_zsmul, LinearMap.smul_apply, hg, smul_eq_mul] at ht
  rw [map_add, map_nsmul, nsmul_eq_mul]
  refine dvd_add ⟨p * B v (mk a) - t, ?_⟩ (Dvd.intro _ rfl)
  rw [map_sub, LinearMap.sub_apply]
  linear_combination (-1 : ℤ) * ht - B v (mk a) * hpq
end GlobalTheory.Dict.DualMark
