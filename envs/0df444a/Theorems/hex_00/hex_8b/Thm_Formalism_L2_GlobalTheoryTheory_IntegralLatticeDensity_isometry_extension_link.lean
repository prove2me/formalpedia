-- Prove2me | Theorems.hex_00.hex_8b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_isometry_extension_link
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.isometry_extension_link
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:48:52.765248+00:00
-- url     : https://prove2.me/theorems/008b27c5-2c27-534e-b984-a022081057d6
-- title:
--   Integral Lattice Density: isometry extension link
-- statement:
--   The Integral Lattice Density construction uses the isometry extension link property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/ProvisionExtensionLink.lean#L254-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/ProvisionExtensionLink.lean#L254-L268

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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.isometry_extension_link : LinkIsoExt := by sorry
