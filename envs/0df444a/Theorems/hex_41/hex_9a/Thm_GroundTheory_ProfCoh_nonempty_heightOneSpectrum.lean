-- Prove2me | Theorems.hex_41.hex_9a.Thm_GroundTheory_ProfCoh_nonempty_heightOneSpectrum
-- name    : GroundTheory.ProfCoh.nonempty_heightOneSpectrum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:08:56.819963+00:00
-- url     : https://prove2.me/theorems/419a0b1d-bf08-5c89-8256-6c1d5631819d
-- title:
--   Prof Coh: nonempty height One Spectrum
-- statement:
--   The Prof Coh construction uses the nonempty height One Spectrum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegreeGen.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegreeGen.lean#L36-L39

import Mathlib
import Definitions.hex_f1.hex_45.Def_GroundTheory_GlobalFields_SplittingFromInequality_Decomposition
import Definitions.hex_5a.hex_21.Def_GroundTheory_GlobalFields_FirstInequality
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_f0.hex_0b.Def_GroundTheory_GlobalFields_IdeleClassGroup_InvariantsGalois
import Definitions.hex_16.hex_90.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteMap
import Definitions.hex_41.hex_54.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegreeGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IntermediateField GroundTheory.Global FiniteSubfield IsDedekindDomain Module
open scoped GroundTheory.Global.SemiLocal Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K E : FiniteSubfield} [Fact (K ≤ E)] [IsGalois K.1 E.1]

theorem GroundTheory.ProfCoh.nonempty_heightOneSpectrum (F : Type) [Field F] [NumberField F] :
    Nonempty (HeightOneSpectrum (𝓞 F)) := by sorry
