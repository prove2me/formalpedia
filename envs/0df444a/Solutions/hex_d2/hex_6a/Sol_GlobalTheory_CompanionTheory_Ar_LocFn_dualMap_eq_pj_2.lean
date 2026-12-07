-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.LocFn.dualMap_eq_pj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:14:59.98649+00:00
-- url     : https://prove2.me/submissions/4dd8f656-8ef3-4ba6-8293-d49173550ad2

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_b9.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEigenTangentsPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFn
open Transfer
theorem solution {A T : Type} [CommRing A] [CommRing T] (θ : A →+* T) :
    Formalism.L2.Pj.dualMap θ = GlobalTheory.CompanionTheory.Ar.dualMap θ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
