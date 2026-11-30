-- Prove2me | Theorems.hex_2d.hex_02.Thm_GlobalTheory_CompanionTheory_GlLowest_isRaising_cons
-- name    : GlobalTheory.CompanionTheory.GlLowest.isRaising_cons
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:59:25.526773+00:00
-- url     : https://prove2.me/theorems/2d0208c2-b9ca-52a1-8587-883f65aeba4d
-- title:
--   Gl Lowest: is Raising cons
-- statement:
--   The Gl Lowest construction uses the is Raising cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowDegreeAlgebraFacts.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowDegreeAlgebraFacts.lean#L34-L39

import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_85.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowDegreeAlgebraFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GlLowest
open PositivityTheory.RgDs PositivityTheory.RgDs.K ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
  {L : Fin n → Fin n → Module.End ℂ M} {Φ : M}

theorem GlobalTheory.CompanionTheory.GlLowest.isRaising_cons {p : Fin n × Fin n} {r : List (Fin n × Fin n)} (hp : p.1 < p.2)
    (hr : IsRaising r) : IsRaising (p :: r) := by sorry
