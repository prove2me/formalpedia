-- Prove2me | Theorems.hex_36.hex_65.Thm_GlobalTheory_ResDual_IsFCoc_cocycle
-- name    : GlobalTheory.ResDual.IsFCoc.cocycle
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:15:10.631804+00:00
-- url     : https://prove2.me/theorems/36652ed0-996e-5e9c-bd14-79668d40a173
-- title:
--   Is FCoc: cocycle
-- statement:
--   The Is FCoc construction uses the cocycle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsFCocIff.lean#L46-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsFCocIff.lean#L46-L57

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_cc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFCocIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.ResSel
open GlobalTheory GlobalTheory.ResDual
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (bkP : BKPh X)
  (i : X.Tw) (v : PlE D.host) (hv : v ∈ placesOver D.host.E (X.l i))
variable {bkP i v hv}

theorem GlobalTheory.ResDual.IsFCoc.cocycle {r : ℕ} {ρ : GE N →* GL (Fin r) (X.O0 i)} {y : ↥(DecV N v) → Fin r → X.O0 i}
    (h : IsFCoc bkP i v hv ρ y) (g g' : ↥(DecV N v)) :
    y (g * g') = y g + ((ρ g : GL (Fin r) (X.O0 i)) : Matrix (Fin r) (Fin r) (X.O0 i)).mulVec (y g') := by sorry
