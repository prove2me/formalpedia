-- Prove2me | Theorems.hex_2a.hex_c3.Thm_PositivityTheory_Groth_AltC_cond_map
-- name    : PositivityTheory.Groth.AltC.cond_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:19:26.360521+00:00
-- url     : https://prove2.me/theorems/2ac3b55f-ed8d-5a50-aec7-58798d5e31fd
-- title:
--   Alt C: cond map
-- statement:
--   The Alt C construction uses the cond map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/AltComb.lean#L87-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/AltComb.lean#L87-L96

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_8d.hex_41.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_AltComb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Zc.Cos
open PositivityTheory PositivityTheory.Groth PositivityTheory.Groth.AltC

theorem PositivityTheory.Groth.AltC.cond_map {β α : Type*} {h : ℕ} (f : β → α) (hf : Function.Injective f) (w : List β)
    (E : Fin h → List β) :
    ((∀ i, ((E i).map f).Sublist (w.map f)) ∧ (∀ x ∈ w.map f, ∃! i, x ∈ (E i).map f)) ↔
      ((∀ i, (E i).Sublist w) ∧ (∀ y ∈ w, ∃! i, y ∈ E i)) := by sorry
