-- Prove2me | Theorems.hex_20.hex_79.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SD_hYY_rank1
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SD.hYY_rank1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:17:36.272596+00:00
-- url     : https://prove2.me/theorems/207927e7-f454-5cc8-b14e-f82819aedb40
-- title:
--   SD: h YY rank1
-- statement:
--   The SD construction uses the h YY rank1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PSelfDual.lean#L105-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PSelfDual.lean#L105-L115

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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SD.hYY_rank1 {N N' : ℕ} (X : Matrix (Fin N') (Fin N) D.host.E) (a : D.host.E)
    (x : Fin N → D.host.E) (y : Fin N' → D.host.E) :
    hYY D X (a • Matrix.of fun i j => y i * D.host.conj (x j)) =
      Algebra.trace D.host.K D.host.E
        ((∑ i, D.host.conj (y i) * X.mulVec x i) * D.host.conj a) := by sorry
