-- Prove2me | Theorems.hex_37.hex_47.Thm_GlobalTheory_ParAtCompare_halfOfPrimes_iff_levelPb
-- name    : GlobalTheory.ParAtCompare.halfOfPrimes_iff_levelPb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:14:53.384263+00:00
-- url     : https://prove2.me/theorems/3747be12-96a9-5073-bfe8-c92264e1bc16
-- title:
--   Par At Compare: half Of Primes iff level Pb
-- statement:
--   The Par At Compare construction uses the half Of Primes iff level Pb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/HalfOfPrimesIffLevelPb.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/HalfOfPrimesIffLevelPb.lean#L60-L63

import Mathlib
import Definitions.hex_84.hex_a8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreAt
import Definitions.hex_5f.hex_3f.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HalfLevelCoefficients
import Definitions.hex_2a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HalfOfPrimesIffLevelPb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ParAtCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke

theorem GlobalTheory.ParAtCompare.halfOfPrimes_iff_levelPb (D : D7) :
    HalfLevelCoefficients.HalfOfPrimes D ↔ ∀ pb : Fin 2 → HeightOneSpectrum (𝓞 D.host.K),
      (∀ k, ((D.host.g k : ℕ) : 𝓞 D.host.K) ∈ (pb k).asIdeal) → LevelPb D pb := by sorry
