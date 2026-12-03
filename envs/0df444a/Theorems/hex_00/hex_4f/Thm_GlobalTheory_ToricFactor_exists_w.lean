-- Prove2me | Theorems.hex_00.hex_4f.Thm_GlobalTheory_ToricFactor_exists_w
-- name    : GlobalTheory.ToricFactor.exists_w
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:28:38.760751+00:00
-- url     : https://prove2.me/theorems/004f21fd-a810-556d-850b-3b638ea41b7b
-- title:
--   Toric Factor: exists w
-- statement:
--   The Toric Factor construction uses the exists w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PropEOfAdmissible.lean#L407-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PropEOfAdmissible.lean#L407-L416

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ToNatAddValMul
import Definitions.hex_40.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.ToricFactor
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
variable {X}

theorem GlobalTheory.ToricFactor.exists_w (i : X.Tw) {M : ℕ} (hM : 1 ≤ M) {q : ℕ} (hq : q % (2 * X.l i ^ M) = 1) (n : ℕ) :
    ∃ w : X.O i, w * (q : X.O i) ^ n = 1 ∧ IsLocalRing.residue (X.O i) w = 1 := by sorry
