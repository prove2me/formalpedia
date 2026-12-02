-- Prove2me | Theorems.hex_0b.hex_d1.Thm_RootFieldNumerics_PC_star_act
-- name    : RootFieldNumerics.PC.star_act
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:13:51.980239+00:00
-- url     : https://prove2.me/theorems/0bd1b24e-b010-53a5-9acf-6d843b468950
-- title:
--   PC: star act
-- statement:
--   The PC construction uses the star act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/IpZeroRight.lean#L86-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/IpZeroRight.lean#L86-L87

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_f9.hex_e6.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifRiem
import Definitions.hex_4f.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HermitianRestrictionOrthonormalCoordsStatement
import Definitions.hex_65.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenusEqCardMulSignatureStatement
import Definitions.hex_60.hex_88.Def_Development_WeilBound_CoreStatements_FlagImmersions_IpZeroRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
noncomputable section
open RootFieldNumerics RootFieldNumerics.PC
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
variable (b : Module.Basis (Fin (2 * g)) ℤ Λ)

theorem RootFieldNumerics.PC.star_act (a : 𝓞 E) (ξ : Fin (2 * g) → ℂ) : star (act b a ξ) = act b a (star ξ) := by sorry
