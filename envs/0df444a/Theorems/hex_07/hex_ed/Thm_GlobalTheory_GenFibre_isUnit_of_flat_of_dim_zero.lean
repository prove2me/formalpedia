-- Prove2me | Theorems.hex_07.hex_ed.Thm_GlobalTheory_GenFibre_isUnit_of_flat_of_dim_zero
-- name    : GlobalTheory.GenFibre.isUnit_of_flat_of_dim_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:56:24.789999+00:00
-- url     : https://prove2.me/theorems/07ed4c38-d27b-5e96-a5f1-aef683721c65
-- title:
--   Gen Fibre: is Unit of flat of dim zero
-- statement:
--   The Gen Fibre construction uses the is Unit of flat of dim zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StalkIdealEqTopDimZero.lean#L14-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StalkIdealEqTopDimZero.lean#L14-L30

import Mathlib
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_b1.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkIdComapOfAffine
import Definitions.hex_9d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkGenerizationGermCompat
import Definitions.hex_ce.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasiRegularSeqOfIsFreeGen
import Definitions.hex_1c.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkIdealEqTopDimZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.GenFibre

theorem GlobalTheory.GenFibre.isUnit_of_flat_of_dim_zero {A B : Type} [CommRing A] [CommRing B] [IsLocalRing B]
    (φ : A →+* B) (hφ : φ.Flat) (hd : ringKrullDim B = 0) {a : A} (ha : a ∈ nonZeroDivisors A) :
    IsUnit (φ a) := by sorry
