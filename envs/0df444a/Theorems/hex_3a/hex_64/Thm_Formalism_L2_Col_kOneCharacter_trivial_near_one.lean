-- Prove2me | Theorems.hex_3a.hex_64.Thm_Formalism_L2_Col_kOneCharacter_trivial_near_one
-- name    : Formalism.L2.Col.kOneCharacter_trivial_near_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T06:40:34.416094+00:00
-- url     : https://prove2.me/theorems/3a6404b0-1f95-5ed0-8f50-c1944c212779
-- title:
--   Col: k One Character trivial near one
-- statement:
--   The Col construction uses the k One Character trivial near one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/KOneCharacterTrivialNearOne.lean#L177-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/KOneCharacterTrivialNearOne.lean#L177-L248

import Definitions.hex_01.hex_fb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TwChrOne
import Definitions.hex_04.hex_da.Def_Formalism_LocalToGlobal_Columns_ThetaOpenTwLevQ
import Definitions.hex_81.hex_f6.Def_Formalism_LocalToGlobal_Columns_ChainTwFin
import Definitions.hex_7a.hex_06.Def_Formalism_LocalToGlobal_Columns_UnfoldingNonvanishingDoubleCosetHolds
import Definitions.hex_7c.hex_3a.Def_Formalism_LocalToGlobal_Columns_RecLevelSymExt
import Definitions.hex_ec.hex_f9.Def_Formalism_LocalToGlobal_Columns_StabMapRLInjective
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Theorems.hex_18.hex_b8.Thm_TwChrOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] (P : HeightOneSpectrum (𝓞 E))

theorem Formalism.L2.Col.kOneCharacter_trivial_near_one (n r c : ℕ) (hc : 0 < c) (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) :
    ∃ N : ℕ, 0 < N ∧ ∀ g : ↥(GLint E n P), lqPrinc P N (g : Sp E n ≃ₗ[E] Sp E n) →
      ∃ h : g ∈ (kOneLevel P n r c ξ).H, (kOneLevel P n r c ξ).lam ⟨g, h⟩ = 1 := by sorry
