-- Prove2me | Theorems.hex_1d.hex_6f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HalfLevelCoefficients_halfOfPrimes_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.HalfLevelCoefficients.halfOfPrimes_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:39:25.734061+00:00
-- url     : https://prove2.me/theorems/1d6fd5f6-43c6-586f-af62-592c7716cd2e
-- title:
--   Half Level Coefficients: half Of Primes iff
-- statement:
--   The Half Level Coefficients construction uses the half Of Primes iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/HalfLevelCoefficients.lean#L101-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/HalfLevelCoefficients.lean#L101-L107

import Mathlib
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_97.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatumOfRecordSignature
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_5f.hex_3f.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HalfLevelCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HalfLevelCoefficients
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem GlobalTheory.IndefiniteRowSideFullHecke.HalfLevelCoefficients.halfOfPrimes_iff (D : D7) : HalfOfPrimes D ↔
    ∀ pb : Fin 2 → HeightOneSpectrum (𝓞 D.host.K), PrimesOver D pb →
      ∃ l : Level (hostOfRecord D), l.M = D.host.g 0 * D.host.g 1 ∧ l.A = 1 ∧ l.Mb = halfOf D pb := by sorry
