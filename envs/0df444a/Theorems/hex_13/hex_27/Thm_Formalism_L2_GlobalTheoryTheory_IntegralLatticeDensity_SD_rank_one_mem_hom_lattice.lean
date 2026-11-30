-- Prove2me | Theorems.hex_13.hex_27.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SD_rank_one_mem_hom_lattice
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SD.rank_one_mem_hom_lattice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:22:56.781495+00:00
-- url     : https://prove2.me/theorems/1327fe6a-7d2e-4979-9bd5-2ac0a20768db
-- title:
--   SD: rank one mem hom lattice
-- statement:
--   The SD construction uses the rank one mem hom lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PSelfDual.lean#L87-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PSelfDual.lean#L87-L103

import Mathlib
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_f2.hex_48.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CanonicalTranslateJets
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SD
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits
variable (D : D7)
variable {D}

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SD.rank_one_mem_hom_lattice {N N' : ℕ} (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
    (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E))
    (hL : letI := D.host.cmStar; IsSDLat D.host.E N L)
    {x : Fin N → D.host.E} (hx : x ∈ L) {y : Fin N' → D.host.E} (hy : y ∈ L') :
    (Matrix.of fun i j => y i * D.host.conj (x j)) ∈ homL D L L' := by sorry
