-- Prove2me | Theorems.hex_33.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_Link_provHS_of_use
-- name    : GlobalTheory.CompanionTheory.Ar.Link.provHS_of_use
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T18:53:48.300776+00:00
-- url     : https://prove2.me/theorems/33dab457-adc2-5d45-b617-b0a2fc7de260
-- title:
--   Link: prov HS of use
-- statement:
--   The Link construction uses the prov HS of use property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/MoriwakiBigness/HilbertSamuelApplications/ProvHSOfUse.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/MoriwakiBigness/HilbertSamuelApplications/ProvHSOfUse.lean#L12-L19

import Mathlib
import Definitions.hex_8c.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_HilbertSamuelApplications_HsLinksOfUse
import Definitions.hex_04.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_HilbertSamuelApplications_SelfIntersectionLeOfBoundedInjectionUse
import Definitions.hex_bd.hex_d0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_HilbertSamuelApplications_ArithmeticHilbertSamuelOfSystems
import Definitions.hex_fa.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_HilbertSamuelApplications_SmallSectionsUpperOfUse
import Definitions.hex_c0.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeIndexOfIntersection
import Definitions.hex_ab.hex_9f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_HilbertSamuelApplications_ProvHSOfUse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Link

theorem GlobalTheory.CompanionTheory.Ar.Link.provHS_of_use :
    ReciprocityTheory.ChartRestriction.G.Geo.ArithIntersectionSystemStatement → PositivityTheory.MbHsUse.HSUse →
      ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.MoriwakiBigStatement → ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement → Prov.HS := by sorry
