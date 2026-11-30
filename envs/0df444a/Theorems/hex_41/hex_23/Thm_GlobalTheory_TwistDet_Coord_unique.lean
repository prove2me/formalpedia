-- Prove2me | Theorems.hex_41.hex_23.Thm_GlobalTheory_TwistDet_Coord_unique
-- name    : GlobalTheory.TwistDet.Coord.unique
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:09:35.079689+00:00
-- url     : https://prove2.me/theorems/4123ceb9-c4d7-5216-a73d-3b49c9b35ae5
-- title:
--   Coord: unique
-- statement:
--   The Coord construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalOneSubOne.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalOneSubOne.lean#L43-L48

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
import Definitions.hex_61.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubgroupIsUnit
import Definitions.hex_84.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalOneSubOne
import Theorems.hex_ec.hex_f2.Thm_GlobalTheory_TwistDet_IsChi_unique
import Theorems.hex_0c.hex_cd.Thm_GlobalTheory_TwistDet_IsSub_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistDet
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  {Y : NExp D.R D.host D.what₂ D.LL0 N X} {i : X.Tw} {j : ℕ} {b : Bool} {n : ℕ}
variable {A : Module.End (X.O i) (Y.Fm i j b)} {bs : Fin n → Y.Fm i j b} {e : Fin n → Y.Dat i j b} {x : X.O i}

theorem GlobalTheory.TwistDet.Coord.unique (hbs : LinearIndependent (X.O i) bs) {Q : Finset (PlE D.host)} {M k : ℕ}
    {χ : Multiplicative (DelQM D.host (X.l i) Q M) →* (X.Ok i k)ˣ} {m m' : Matrix (Fin n) (Fin n) (X.Ok i k)}
    (h : Coord A bs e x Q M k χ m) (h' : Coord A bs e x Q M k χ m') : m = m' := by sorry
