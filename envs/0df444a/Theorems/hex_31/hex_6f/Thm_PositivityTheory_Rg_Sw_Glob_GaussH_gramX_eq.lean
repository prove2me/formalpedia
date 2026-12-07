-- Prove2me | Theorems.hex_31.hex_6f.Thm_PositivityTheory_Rg_Sw_Glob_GaussH_gramX_eq
-- name    : PositivityTheory.Rg.Sw.Glob.GaussH.gramX_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:30:50.029847+00:00
-- url     : https://prove2.me/theorems/316f8752-a471-51d5-a44f-b1d0cc7b3cca
-- title:
--   Gauss H: gram X eq
-- statement:
--   The Gauss H construction uses the gram X eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GaussA.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GaussA.lean#L26-L29

import Definitions.hex_43.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussSt
import Definitions.hex_48.hex_f9.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussA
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.GaussH
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.GaussH.gramX_eq (ε : Fin m → Bool) (u : Fin m → Fin n → ℂ) :
    gramX ε u = gramB ε true u - gramB ε false u := by sorry
