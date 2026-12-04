-- Prove2me | Theorems.hex_03.hex_e0.Thm_PositivityTheory_Rg_Sw_Glob_DenseP_inv_nU
-- name    : PositivityTheory.Rg.Sw.Glob.DenseP.inv_nU
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:55:00.810206+00:00
-- url     : https://prove2.me/theorems/03e09235-d7e0-5bdd-b8a3-109a23eaf019
-- title:
--   Dense P: inv n U
-- statement:
--   The Dense P construction uses the inv n U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DenseA.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DenseA.lean#L27-L28

import Definitions.hex_80.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DenseD
import Definitions.hex_88.hex_80.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DenseA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.DenseP
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.DenseP.inv_nU (x : Matrix (Fin n) (Fin n) ℂ) : (nU x)⁻¹ = nU (-x) := by sorry
