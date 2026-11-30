-- Prove2me | solution 1 for LateralTheory.E.t_E2Cut.IT.qc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:49:44.99242+00:00
-- url     : https://prove2.me/submissions/6aeff516-3bbf-4a4f-8a94-54cf89e4fe9e

import Definitions.hex_f7.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterETwo
import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Theorems.hex_be.hex_e6.Thm_LateralTheory_E_t_E2Cut_IL_qc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E2Cut
namespace LateralTheory.E.t_E2Cut
namespace IT
theorem _root_.solution {X S : Scheme.{0}} {p : X ⟶ S} (h : IT p) : QuasiCompact p ∧ QuasiSeparated p := by
  induction h with
  | int p hp => exact ⟨inferInstance, inferInstance⟩
  | step c k p _ hc e ih =>
    obtain ⟨_, _⟩ := hc.qc
    obtain ⟨_, _⟩ := ih
    subst e
    exact ⟨inferInstance, inferInstance⟩
end IT
end LateralTheory.E.t_E2Cut
