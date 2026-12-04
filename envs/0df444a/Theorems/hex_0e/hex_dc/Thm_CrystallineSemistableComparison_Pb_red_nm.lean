-- Prove2me | Theorems.hex_0e.hex_dc.Thm_CrystallineSemistableComparison_Pb_red_nm
-- name    : CrystallineSemistableComparison.Pb.red_nm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:24:29.585565+00:00
-- url     : https://prove2.me/theorems/0edced9f-e4e2-5c99-8008-70d1c6eb3123
-- title:
--   Pb: red nm
-- statement:
--   The Pb construction uses the red nm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/DividedPowerReduction/CoefficientReductionFirstChernClassTateTwist.lean#L27-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/DividedPowerReduction/CoefficientReductionFirstChernClassTateTwist.lean#L27-L38

import Mathlib
import Definitions.hex_04.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RedKillsToSome
import Definitions.hex_99.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoefficientReductionFirstChernClassTateTwist
import Definitions.hex_5f.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueIsFirstChernTorsionFree
import Definitions.hex_62.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullRetype
import Definitions.hex_33.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFirstChernThickeningMuBOfIsFirstChernDeRham
import Definitions.hex_25.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullSqLePullToSq
import Definitions.hex_a3.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstChernPullback
import Definitions.hex_e5.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClsEqOfEq
import Definitions.hex_2e.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RedMorCupOne
import Definitions.hex_4a.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RedTrans
import Definitions.hex_14.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RedMCup
import Definitions.hex_62.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullUnitClass
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_2b.hex_5d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_IsFirstChernThickening
import Definitions.hex_dd.hex_8f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_CoefficientReductionFirstChernClassTateTwist
import Theorems.hex_bb.hex_ee.Thm_GlobalTheory_CompanionTheory_RedNat_red_nm
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb

theorem CrystallineSemistableComparison.Pb.red_nm : ∀ {O A₁ A₂ R₁ R₂ Λ₁ Λ₂ : Type} [CommRing O] [CommRing A₁] [CommRing A₂] [Algebra O A₁] [Algebra O A₂] [CommRing R₁]
    [CommRing R₂] [CommRing Λ₁] [CommRing Λ₂] {I₁ : Ideal A₁} {I₂ : Ideal A₂} {γ₁ : DividedPowers I₁} {γ₂ : DividedPowers I₂}
    {J₁ : Ideal R₁} {J₂ : Ideal R₂} {δ₁ : DividedPowers J₁} {δ₂ : DividedPowers J₂} {κ₁ : O →+* R₁ ⧸ J₁} {κ₂ : O →+* R₂ ⧸ J₂}
    {l n : ℕ} (d₁ : RedIn δ₁ κ₁ γ₁ l n) (d₂ : RedIn δ₂ κ₂ γ₂ l n) {X₁ X₂ : Scheme.{0}} {q₁ : X₁ ⟶ Spec (CommRingCat.of O)}
    {q₂ : X₂ ⟶ Spec (CommRingCat.of O)} (s : ℕ) {σ : A₁ →+* A₂} (nm : NMor γ₁ q₁ (κA O I₁) γ₂ q₂ (κA O I₂) σ) {σ' : R₁ →+* R₂}
    (m : Mor (nlFun δ₁ l X₁ q₁ κ₁) (nlFun δ₂ l X₂ q₂ κ₂) σ') (c₁ : Λ₁ →+* R₁) (c₂ : Λ₂ →+* R₂) (lam₁ : Λ₁ →+* A₁) (lam₂ : Λ₂ →+* A₂)
    (hc₁ : ∀ a, d₁.ρ (c₁ a) = Ideal.Quotient.mk _ (lam₁ a)) (hc₂ : ∀ a, d₂.ρ (c₂ a) = Ideal.Quotient.mk _ (lam₂ a))
    (σ₀ : Λ₁ →+* Λ₂) (h₀ : ∀ a, σ' (c₁ a) = c₂ (σ₀ a)),
    (∀ (B : CommRingCat.{0}) (y : PtOver X₂ q₂ κ₂ B), (show PtOver X₁ q₁ κ₁ B from m.pt.app B y).1.2 = y.1.2 ≫ nm.u) →
    (∀ x, d₂.ρ (σ' x) = lnMap σ l le_rfl (d₁.ρ x)) → ∀ (r : Option ℤ) (j : ℕ) (x : CH.H (B.OM (nlFun δ₁ l X₁ q₁ κ₁) c₁) j),
    (redMor q₂ s d₂ {⊤} c₂ lam₂ hc₂ r).pull j ((B.omMor m σ₀ h₀).pull j x) =
      nmHM nm l s r n j ((redMor q₁ s d₁ {⊤} c₁ lam₁ hc₁ r).pull j x) := by sorry
