-- Prove2me | Theorems.hex_38.hex_0c.Thm_GlobalTheory_MomT_CosetSum_lat
-- name    : GlobalTheory.MomT.CosetSum.lat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:40:28.161006+00:00
-- url     : https://prove2.me/theorems/380cdc13-b0af-5872-b5d4-0ce16d18ee7f
-- title:
--   Coset Sum: lat
-- statement:
--   The Coset Sum construction uses the lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MomentsCosetSum.lean#L36-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MomentsCosetSum.lean#L36-L124

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_d8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexEqOfSelfDualAlternatingStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_3f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrimeStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_d0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRationalStatement
import Definitions.hex_74.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFactsStatement
import Definitions.hex_7c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSumStatement
import Definitions.hex_63.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShapeStatement
import Definitions.hex_f2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsTranslateRationalPointUnitDenominatorStatement
import Definitions.hex_5a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsCosetSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.CosetSum
variable {E : Type} [Field E] [NumberField E] {H : Type} [AddCommGroup H] [Module E H] [Module (𝓞 E) H]
  [IsScalarTower (𝓞 E) E H]

theorem GlobalTheory.MomT.CosetSum.lat [StarRing E] (M M'' B : Submodule (𝓞 E) H) (ω : H → H → ℝ) (π σ : 𝓞 E) (p g c : ℕ)
    (hπσ : π * σ = p) (hcop : IsCoprime π σ) (hp0 : p ≠ 0) (hg : g.Coprime p) (hc : c.Coprime p)
    (hadd : ∀ x y z, ω x (y + z) = ω x y + ω x z) (hanti : ∀ x y, ω x y = -ω y x)
    (hstar : ∀ (r : E) x y, ω (r • x) y = ω x (star r • y)) (hσ : star (π : E) = σ)
    (hM : ∀ x, x ∈ M ↔ ∀ y ∈ M, ∃ n : ℤ, ω x y = n) (hM'' : ∀ x, x ∈ M'' ↔ ∀ y ∈ M'', ∃ n : ℤ, ω x y = n)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ∃ n : ℤ, ω x y = n)
    (h1 : ∀ y ∈ M, (π : E) • y ∈ M'') (h2 : ∀ y ∈ M'', (σ : E) • y ∈ M)
    (b1 : ∀ y ∈ M, ((g : E) * ((π : E) / σ)) • y ∈ B) (b2 : ∀ y ∈ B, ((g : E) * ((σ : E) / π)) • y ∈ M) :
    ∃ B' B₁ B₂ : AddSubgroup H,
      (∀ y, y ∈ B' ↔ y ∈ B ∧ ∀ m ∈ M ⊓ M'', ∃ n : ℤ, ω ((((c * g : ℕ) : E) * σ) • m) y = n) ∧ B₁ ≤ B' ∧ B₂ ≤ B' ∧
      (∀ y ∈ B, y ∈ M → y ∈ B') ∧ (∀ y ∈ B', ∃ y₁ ∈ B₁, ∃ y₂ ∈ B₂, y - (y₁ + y₂) ∈ M.toAddSubgroup) ∧
      (∀ y₁ ∈ B₁, ∀ y₂ ∈ B₂, y₁ + y₂ ∈ M.toAddSubgroup → y₁ ∈ M.toAddSubgroup) ∧
      (∀ R, IsReps M.toAddSubgroup B₁ R → IsReps M.toAddSubgroup M''.toAddSubgroup R) ∧ ∀ y ∈ B₂, (g : E) • y ∈ M := by sorry
