-- Prove2me | Theorems.hex_35.hex_62.Thm_GlobalTheory_GenericIso_bijective_residueField
-- name    : GlobalTheory.GenericIso.bijective_residueField
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:30:42.612634+00:00
-- url     : https://prove2.me/theorems/356204ab-83c7-461b-8160-054cde7ce3fb
-- title:
--   Generic Iso: bijective residue Field
-- statement:
--   The Generic Iso construction uses the bijective residue Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsIsoGenericOfDenseFibres.lean#L94-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsIsoGenericOfDenseFibres.lean#L94-L108

import Mathlib
import Definitions.hex_fb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowSmulKerEqZeroOfDense
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_fd.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoGenericOfDenseFibres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TensorProduct
open GlobalTheory
open GlobalTheory.GenericIso
variable {R A₀ A : Type} [CommRing R] [CommRing A₀] [CommRing A] [Algebra R A₀] [Algebra R A]
  (f : A₀ →ₐ[R] A) (B : Type) [CommRing B] [Algebra R B]

theorem GlobalTheory.GenericIso.bijective_residueField (K : Type) [Field K] [Algebra R K] (x : PrimeSpectrum R)
    (hx : x.asIdeal = RingHom.ker (algebraMap R K))
    (H : Function.Bijective (Algebra.TensorProduct.map (AlgHom.id R K) f)) :
    Function.Bijective (Algebra.TensorProduct.map (AlgHom.id R x.asIdeal.ResidueField) f) := by sorry
