-- Prove2me | Theorems.hex_18.hex_c5.Thm_GlobalTheory_TwistDet_map_det_polyMat
-- name    : GlobalTheory.TwistDet.map_det_polyMat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:17:36.467032+00:00
-- url     : https://prove2.me/theorems/18c55d4c-86e6-5964-b264-21b9a4bf2134
-- title:
--   Twist Det: map det poly Mat
-- statement:
--   The Twist Det construction uses the map det poly Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalOneSubOne.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalOneSubOne.lean#L18-L24

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
import Definitions.hex_61.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubgroupIsUnit
import Definitions.hex_84.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalOneSubOne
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

theorem GlobalTheory.TwistDet.map_det_polyMat {O S S' : Type} [CommRing O] [CommRing S] [CommRing S'] {n : ℕ} (r : ℕ)
    (t : ℕ → Matrix (Fin n) (Fin n) O) (f : O →+* S) (y : S) (φ : S →+* S') :
    φ (polyMat r t f y).det = (polyMat r t (φ.comp f) (φ y)).det := by sorry
