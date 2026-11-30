-- Prove2me | solution 1 for GlobalTheory.Dict.Poisson.mem_of_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:56:28.647478+00:00
-- url     : https://prove2.me/submissions/dfc781e7-6ac2-4f42-8e21-88069f7bba09

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_42.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FourierTranslatesVacuumRootsLevelPoints
import Theorems.hex_f8.hex_53.Thm_GlobalTheory_SW_TensVac_Good_ip_eq_zero
import Theorems.hex_5d.hex_5d.Thm_GlobalTheory_SW_TensVac_Good_vac
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_SW_TensVac_heisG_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Poisson
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.SW.TensVac GlobalTheory.SW.TensLat
open scoped ComplexConjugate Real Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {w : E} {A A' : AddSubgroup (Matrix (Fin n) (Fin r) E)}
namespace GlobalTheory.Dict.Poisson
theorem _root_.solution (idx : Fin g ≃ X.Ψ × Fin r) (hs : IsSympl X bas) (hn : Even n)
    (hA : Good X w A) {p : TF n g} (hp : IsSB p) (h0 : p ≠ 0)
    (hfix : ∀ u ∈ A, epsW X w u • heisG X bas u p = p) {y}
    (hy : epsW X w y • heisG X bas y p = p) : y ∈ A := by
  by_contra hyA
  obtain ⟨v, hv, huniq⟩ := GlobalTheory.SW.TensVac.Good.vac hs hA
  obtain ⟨c, rfl⟩ := huniq p hp hfix
  have hc : c ≠ 0 := by
    rintro rfl
    exact h0 (zero_smul ℂ v)
  have hvy : epsW X w y • heisG X bas y v = v := by
    rw [heisG_smul, smul_comm] at hy
    exact smul_right_injective _ hc hy
  have h1 := GlobalTheory.SW.TensVac.Good.ip_eq_zero idx hs hn hA hv hyA
  rw [hvy, hv.2.1] at h1
  exact one_ne_zero h1
end GlobalTheory.Dict.Poisson
