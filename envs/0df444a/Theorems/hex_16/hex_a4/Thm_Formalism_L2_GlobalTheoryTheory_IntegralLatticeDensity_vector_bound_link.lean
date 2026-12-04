-- Prove2me | Theorems.hex_16.hex_a4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_vector_bound_link
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.vector_bound_link
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:46:15.644516+00:00
-- url     : https://prove2.me/theorems/16a4a147-7157-588a-b724-a884889f53aa
-- title:
--   Integral Lattice Density: vector bound link
-- statement:
--   The Integral Lattice Density construction uses the vector bound link property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/ProvisionExtensionLink.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/ProvisionExtensionLink.lean#L38-L39

import Mathlib
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_30.hex_39.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ProvisionExtensionLink
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.FrobeniusOrbits Classical

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.vector_bound_link : LinkVecB := by sorry
