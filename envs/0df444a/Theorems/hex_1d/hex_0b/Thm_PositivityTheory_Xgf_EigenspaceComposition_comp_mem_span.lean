-- Prove2me | Theorems.hex_1d.hex_0b.Thm_PositivityTheory_Xgf_EigenspaceComposition_comp_mem_span
-- name    : PositivityTheory.Xgf.EigenspaceComposition.comp_mem_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:37:41.229113+00:00
-- url     : https://prove2.me/theorems/1d0b10b7-014c-59c8-b013-a2360345dbc9
-- title:
--   Eigenspace Composition: comp mem span
-- statement:
--   The Eigenspace Composition construction uses the comp mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/FrameBCLin.lean#L37-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/FrameBCLin.lean#L37-L47

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_c4.hex_94.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_FrameBCLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.EigenspaceComposition
open GlobalTheory.CompanionTheory.Ar
variable {F F' : Type} [Field F] [Field F'] (f : F →+* F') {N : ℕ} {O : Type} [CommRing O]
  (ρ : O →+* Module.End F (Fin N → F)) (ρ' : O →+* Module.End F' (Fin N → F')) (τ : O →+* F)
variable {f ρ ρ' τ}

theorem PositivityTheory.Xgf.EigenspaceComposition.comp_mem_span {ι : Type} (g : ι → Fin N → F) (w : Fin N → F) (hw : w ∈ Submodule.span F (Set.range g)) :
    f ∘ w ∈ Submodule.span F' (Set.range fun s => f ∘ g s) := by sorry
