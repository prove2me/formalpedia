-- Prove2me | Theorems.hex_39.hex_75.Thm_GlobalTheory_Dict_CoverFourier_finsum_tens
-- name    : GlobalTheory.Dict.CoverFourier.finsum_tens
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:50:48.882728+00:00
-- url     : https://prove2.me/theorems/3975fd74-4fe2-5cfe-ae40-c78a8fd2721e
-- title:
--   Cover Fourier: finsum tens
-- statement:
--   The Cover Fourier construction uses the finsum tens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/CoverFourierCoeffEqFiniteFourierSum.lean#L76-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/CoverFourierCoeffEqFiniteFourierSum.lean#L76-L139

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_29.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatchStatement
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
import Definitions.hex_56.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CoverFourierCoeffEqFiniteFourierSum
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
omit [IsCMField E]

theorem GlobalTheory.Dict.CoverFourier.finsum_tens {Λ : Lt E n} {L : Lt E r} {𝔟 𝔪 : Ideal (𝓞 E)} (hcop : IsCoprime 𝔟 𝔪) {s : 𝓞 E}
    (hs : s - 1 ∈ 𝔪) (hs1 : ∀ v ∈ Λ, ∀ b, IsIntegral ℤ ((s : E) * v b))
    (hs2 : ∀ b, (Pi.single b (s : E) : Fin n → E) ∈ Λ) (G : Matrix (Fin n) (Fin r) E → ℂ)
    (hGs : ∀ y ∈ tens Λ (𝔟 • L), G y = G ((s : E) • y))
    (hG : ∀ z z' : Matrix (Fin n) (Fin r) E, (∀ b, z b ∈ L) → (∀ b, z b - z' b ∈ 𝔪 • L) → G z = G z')
    {T : Type} (z : T → Matrix (Fin n) (Fin r) E) (hz : ∀ i b, z i b ∈ L)
    (hinj : ∀ i j, (∀ b, z i b - z j b ∈ 𝔪 • L) → i = j)
    (hsupp : ∀ w : Matrix (Fin n) (Fin r) E, (∀ b, w b ∈ L) → G w ≠ 0 → ∃ i, ∀ b, w b - z i b ∈ 𝔪 • L) :
    ∑ᶠ cl : tens Λ (𝔟 • L) ⧸ (tens Λ ((𝔟 * 𝔪) • L)).addSubgroupOf _,
      G (cl.out : Matrix (Fin n) (Fin r) E) = ∑ᶠ i, G (z i) := by sorry
