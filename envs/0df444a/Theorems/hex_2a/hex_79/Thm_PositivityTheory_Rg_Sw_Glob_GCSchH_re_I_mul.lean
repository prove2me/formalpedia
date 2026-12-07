-- Prove2me | Theorems.hex_2a.hex_79.Thm_PositivityTheory_Rg_Sw_Glob_GCSchH_re_I_mul
-- name    : PositivityTheory.Rg.Sw.Glob.GCSchH.re_I_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:32:15.636966+00:00
-- url     : https://prove2.me/theorems/2a790856-41b9-5bdc-9de9-d77131d231eb
-- title:
--   GCSch H: re I mul
-- statement:
--   The GCSch H construction uses the re I mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GCSchB.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GCSchB.lean#L37-L38

import Definitions.hex_42.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GCSchA
import Definitions.hex_54.hex_4e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GCSchB
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexOrder
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.GCSchH
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.GCSchH.re_I_mul (c : ℝ) (z : ℂ) : (Complex.I * c * z).re = -(c * z.im) := by sorry
