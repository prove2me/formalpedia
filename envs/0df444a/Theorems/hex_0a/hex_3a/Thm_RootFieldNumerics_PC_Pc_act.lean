-- Prove2me | Theorems.hex_0a.hex_3a.Thm_RootFieldNumerics_PC_Pc_act
-- name    : RootFieldNumerics.PC.Pc_act
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:14:07.180529+00:00
-- url     : https://prove2.me/theorems/0a3aa006-7213-54e0-8767-244fb83dc088
-- title:
--   PC: Pc act
-- statement:
--   The PC construction uses the Pc act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/IpZeroRight.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/IpZeroRight.lean#L82-L84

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

theorem RootFieldNumerics.PC.Pc_act (R : RiemLat E g Λ) (a : 𝓞 E) (ξ : Fin (2 * g) → ℂ) : Pc b R (act b a ξ) = R.B a (Pc b R ξ) := by sorry
