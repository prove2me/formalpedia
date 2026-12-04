-- Prove2me | Theorems.hex_2d.hex_2c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_trace_zero_of_norm_zero_level_zero
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.trace_zero_of_norm_zero_level_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:01:45.383185+00:00
-- url     : https://prove2.me/theorems/2d2cf597-d862-52bf-ac1c-56c9a7cbe333
-- title:
--   Local Lattice Bases: trace zero of norm zero level zero
-- statement:
--   The Local Lattice Bases construction uses the trace zero of norm zero level zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/CongruenceNoKernelOfLevelZeroIdentities.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/CongruenceNoKernelOfLevelZeroIdentities.lean#L36-L44

import Definitions.hex_50.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdelicFunctionExtendsFromClasses
import Definitions.hex_21.hex_26.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondPreservesRationalFormZero
import Definitions.hex_03.hex_e2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfHeckeRamified
import Definitions.hex_3f.hex_fc.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfLevelZeroIdentities
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms
variable (D : D7) (u : D.what₂.Word)
variable {D u}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.trace_zero_of_norm_zero_level_zero (ht : TraceDiamondInvariantLevelZero D u) (v : (D.mem u).A.vT) (φ : Fn D u 0)
    (hφ : φ ∈ (D.fm u).Fi 0) (hN : Nm D u 0 v φ = 0) : trp D u 0 v φ = 0 := by sorry
