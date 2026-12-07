-- Prove2me | solution 2 for GlobalTheory.RealGal.QCM.gauss_K
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:58:56.889485+00:00
-- url     : https://prove2.me/submissions/1441a6e4-51c1-4986-af6e-798c5ebabfe2

import Mathlib
import Definitions.hex_6f.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BcDefs
import Definitions.hex_bd.hex_0e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_RealGaloisRepresentations_IwahoriSphericalTransfer_FinrankAdjoinSqrtNegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published UpperTheory.V.Af.Bc
open GlobalTheory GlobalTheory.RealGal
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
open Polynomial
open scoped IntermediateField
theorem solution [IsTotallyReal F] {i : Ω} (hi : i ^ 2 = -1) : (QCM.gauss (F := F) hi).K = F⟮i⟯ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
