-- Prove2me | solution 1 for GlobalTheory.Dict.DualMark.isDual_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:07:19.798874+00:00
-- url     : https://prove2.me/submissions/b21a769d-11ec-4b13-97d0-d45562cf01b3

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_3e.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ZeroNotAdmissibleOfRankPos
import Definitions.hex_f4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatch
import Theorems.hex_c3.hex_ee.Thm_GlobalTheory_Dict_DualMark_smul_eq_nsmul
import Theorems.hex_8b.hex_47.Thm_GlobalTheory_Dict_DualMark_zpow_eq_iff
import Theorems.hex_fe.hex_88.Thm_GlobalTheory_Dict_DualMark_ef_inv_smul
import Theorems.hex_7e.hex_52.Thm_GlobalTheory_Dict_DualMark_prod_le
import Theorems.hex_e7.hex_68.Thm_GlobalTheory_Dict_DualMark_level_ne
import Theorems.hex_dc.hex_3d.Thm_GlobalTheory_LevelPairing_cSep_spec
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {H : Host E} {Dw : Datum H}
  {l : Geo.Tor.Level H} {X : Data E r} {L : Lt E r}
namespace GlobalTheory.Dict.DualMark
theorem _root_.solution {B : LinearMap.BilinForm ℤ L} (hB : ∀ x y : L, EF X x y = B x y) (k : ℕ)
    (mk δ : Dw.La →ₗ[𝓞 E] L) :
    IsDual X l (cexp (2 * Real.pi * I * (k / l.M))) L (L.subtype ∘ₗ mk) (L.subtype ∘ₗ δ) ↔
      ∀ x, ∀ a ∈ Mfr l • (⊤ : Submodule (𝓞 E) Dw.La), (l.M : ℤ) ∣ (k : ℤ) * Dw.EF x a + B (δ x) (mk a) := by
  have key : ∀ x, ∀ a ∈ Mfr l • (⊤ : Submodule (𝓞 E) Dw.La),
      (cexp (2 * Real.pi * I * (k / l.M)) ^ Dw.EF x (cSep l • a) =
        cexp (-(2 * Real.pi * I * ((EF X (δ x) (((l.M : E)⁻¹) • (mk a : Fin r → E)) : ℚ) : ℂ))) ↔
      (l.M : ℤ) ∣ (k : ℤ) * Dw.EF x a + B (δ x) (mk a)) := by
    intro x a ha
    obtain ⟨z, hz⟩ := smul_eq_nsmul (prod_le l) (LevelPairing.cSep_spec l).2 ha
    rw [sub_smul, one_smul, sub_eq_iff_eq_add] at hz
    rw [ef_inv_smul, hB, zpow_eq_iff (level_ne l), hz, map_add, map_nsmul, nsmul_eq_mul, mul_add, add_assoc]
    exact dvd_add_right (Dvd.dvd.mul_left (Dvd.intro _ rfl) _)
  exact ⟨fun h x a ha => (key x a ha).1 (h.pair x a ha),
    fun h => ⟨fun a => (δ a).2, fun x a ha => (key x a ha).2 (h x a ha)⟩⟩
end GlobalTheory.Dict.DualMark
