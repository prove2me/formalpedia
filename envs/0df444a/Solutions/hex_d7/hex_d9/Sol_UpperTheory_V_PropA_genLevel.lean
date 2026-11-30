-- Prove2me | solution 1 for UpperTheory.V.PropA.genLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:55:54.936715+00:00
-- url     : https://prove2.me/submissions/f85824f1-2f1b-4a80-b7d1-42b26aa5e033

import Mathlib
import Definitions.hex_03.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_CokLenLeOfRangeLe
import Definitions.hex_b3.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ABoundOfDescends
import Definitions.hex_cb.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ExistsGen
import Definitions.hex_dd.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_CycRange
import Definitions.hex_89.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_PrincGen
import Definitions.hex_f5.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_CycMemPrincIff
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_GenLevel
import Theorems.hex_3a.hex_35.Thm_UpperTheory_V_Tower_cycRange
import Theorems.hex_00.hex_2f.Thm_UpperTheory_V_Tower_muQ
import Theorems.hex_0e.hex_cf.Thm_UpperTheory_V_Tower_princGen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V UpperTheory.V.PropA NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Tower
namespace UpperTheory.V.PropA
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (L₀ : Type) [Field L₀] [NumberField L₀], HasMuQ l L₀ →
      ∃ γ : G L₀ (AlgebraicClosure L₀), IsGen l ⊤ γ ∧ IsLevel l (cycZ L₀ _ l γ : ℤ_[l]) (cZero l L₀) ∧
        ∃ ζ : L₀, IsPrimitiveRoot ζ (l ^ cZero l L₀) := by
  intro l _ L₀ _ _ hmu
  have hM := muQ L₀ (AlgebraicClosure L₀) l
  have hq : qExp l ≤ cZero l L₀ := hM.2.2.1.mp hmu
  have hP := princGen l (cZero l L₀) hq
  obtain ⟨u, hu, hu'⟩ : ∃ u ∈ KStar.TotallyRealRoots.princ l (cZero l L₀), u ∉ KStar.TotallyRealRoots.princ l (cZero l L₀ + 1) := by
    by_contra hne
    push_neg at hne
    have h1 := hP.2.2 1
    rw [Subgroup.relIndex_eq_one.mpr hne, pow_one] at h1
    exact (Fact.out : l.Prime).one_lt.ne h1
  have hr := cycRange L₀ (AlgebraicClosure L₀) l hmu
  obtain ⟨γ, hγ⟩ : u ∈ (cycZ L₀ (AlgebraicClosure L₀) l).range := hr ▸ hu
  refine ⟨γ, ⟨Subgroup.mem_top _, ?_⟩, ?_, (hM.1 _).mpr le_rfl⟩
  · rw [← MonoidHom.range_eq_map, hr, hγ]
    exact (hP.1 u hu).mpr hu'
  · rw [hγ]
    exact (hP.2.1 u hu hu').1
end UpperTheory.V.PropA
