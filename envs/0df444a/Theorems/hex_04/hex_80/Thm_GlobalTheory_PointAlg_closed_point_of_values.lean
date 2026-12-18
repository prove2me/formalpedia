-- Prove2me | Theorems.hex_04.hex_80.Thm_GlobalTheory_PointAlg_closed_point_of_values
-- name    : GlobalTheory.PointAlg.closed_point_of_values
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T00:30:31.775086+00:00
-- url     : https://prove2.me/theorems/04802d0b-6e9e-51bf-9443-2142453901e8
-- title:
--   Point Alg: closed point of values
-- statement:
--   The Point Alg construction uses the closed point of values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedPointOfValuesInSmallAlgClosed.lean#L20-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedPointOfValuesInSmallAlgClosed.lean#L20-L90

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_35.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqMaximalIdealOfTrdegLe
import Definitions.hex_39.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointOfValuesInSmallAlgClosed
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing NumberField
open GlobalTheory GlobalTheory.PointAlg

theorem GlobalTheory.PointAlg.closed_point_of_values (F A R K : Type) [Field F] [NumberField F] [CommRing A] [IsDomain A] [CommRing R]
    [IsLocalRing R] [Field K] (b : F →+* A) (hb : b.EssFiniteType) (ψ : A →+* R) (hψ : GlobalTheory.TChart.IsComplAt ψ)
    (ev : R →+* K) (k₀ : Subfield K) (hk : Nonempty (k₀ →+* AlgebraicClosure (ResidueField R)))
    (hev : ∀ a, ev (ψ a) ∈ k₀) : (∀ r ∈ maximalIdeal R, ev r = 0) ∧ ∀ r, ev r ∈ k₀ := by sorry
