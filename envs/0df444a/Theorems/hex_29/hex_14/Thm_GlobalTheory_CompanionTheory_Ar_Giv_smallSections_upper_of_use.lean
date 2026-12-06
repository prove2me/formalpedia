-- Prove2me | Theorems.hex_29.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_Giv_smallSections_upper_of_use
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.smallSections_upper_of_use
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:35:34.161287+00:00
-- url     : https://prove2.me/theorems/29143544-741e-5b7b-be5c-7e53e0d4ba13
-- title:
--   Giv: small Sections upper of use
-- statement:
--   The Giv construction uses the small Sections upper of use property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/MoriwakiBigness/HilbertSamuelApplications/SmallSectionsUpperOfUse.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/MoriwakiBigness/HilbertSamuelApplications/SmallSectionsUpperOfUse.lean#L8-L19

import Mathlib
import Definitions.hex_1e.hex_db.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_HilbertSamuelApplications_SmallGeneratedCountUpperOfUse
import Definitions.hex_84.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HilbertSamuelG7sOfStatements
import Definitions.hex_fa.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_HilbertSamuelApplications_SmallSectionsUpperOfUse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv

theorem GlobalTheory.CompanionTheory.Ar.Giv.smallSections_upper_of_use :
    ReciprocityTheory.ChartRestriction.G.Geo.ArithIntersectionSystemStatement → PositivityTheory.MbHsUse.HSUse →
      ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement → ArithmeticHilbertSamuelUpperBoundNumberField := by sorry
