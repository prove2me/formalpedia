-- Prove2me | solution 2 for GlobalTheory.LatDRCrd.isDominant_spMap_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T20:33:21.574499+00:00
-- url     : https://prove2.me/submissions/9369ae65-408d-44f0-ab22-5444c25de641

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_26.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDominantSpMapOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.FactorDepth
open GlobalTheory GlobalTheory.LatDRCrd
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (h : Function.Injective φ) : IsDominant (spMap φ) := by
  apply isDominant_of_of_appTop_injective
  have e : (spMap φ).appTop = (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ CommRingCat.ofHom φ ≫
      (Scheme.ΓSpecIso (CommRingCat.of S)).inv := by
    rw [Scheme.ΓSpecIso_inv_naturality]; simp
  rw [e]
  have i1 := (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.injective
  have i2 := (Scheme.ΓSpecIso (CommRingCat.of S)).commRingCatIsoToRingEquiv.symm.injective
  exact i2.comp (h.comp i1)
