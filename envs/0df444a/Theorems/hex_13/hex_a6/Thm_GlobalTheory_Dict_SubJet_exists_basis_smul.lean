-- Prove2me | Theorems.hex_13.hex_a6.Thm_GlobalTheory_Dict_SubJet_exists_basis_smul
-- name    : GlobalTheory.Dict.SubJet.exists_basis_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:48:10.545014+00:00
-- url     : https://prove2.me/theorems/13a6b85b-d11d-5777-94c7-cd9300a23bee
-- title:
--   Sub Jet: exists basis smul
-- statement:
--   The Sub Jet construction uses the exists basis smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsThetaSublatticeJetNeZero.lean#L215-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsThetaSublatticeJetNeZero.lean#L215-L236

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_FlatMemLatIffStdLat
import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_49.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTranslateJetNeZero
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_13.hex_80.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsBasisSpanEqOfCommensurable
import Definitions.hex_c6.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HermFormDiagonalEq
import Definitions.hex_cc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTorusOfSelfD
import Definitions.hex_6a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_CoeffEqZeroOfOrthonormal
import Definitions.hex_a2.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaSublatticeJetNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.SubJet
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.SW GlobalTheory.SW.TensLat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} {X : Data E r} {L : Lt E r}
  {𝔐 : Ideal (𝓞 E)} {M : ℕ}

theorem GlobalTheory.Dict.SubJet.exists_basis_smul {κ : Type} [Fintype κ] (pl : (Fin r → E) →+ (Fin g → ℂ))
    (b₀ : Module.Basis κ ℝ (Fin g → ℂ))
    (hb₀ : ∀ z, z ∈ Submodule.span ℤ (Set.range b₀) ↔ ∃ u ∈ L, z = pl u) (hM0 : M ≠ 0)
    (hM : 𝔐 * conjI 𝔐 = Ideal.span {(M : 𝓞 E)}) :
    ∃ b₁ : Module.Basis κ ℝ (Fin g → ℂ), ∀ z, z ∈ Submodule.span ℤ (Set.range b₁) ↔ ∃ u ∈ 𝔐 • L, z = pl u := by sorry
