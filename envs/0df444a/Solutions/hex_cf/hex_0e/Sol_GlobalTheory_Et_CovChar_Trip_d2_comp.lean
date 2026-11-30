-- Prove2me | solution 1 for GlobalTheory.Et.CovChar.Trip.d2_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:53:25.72767+00:00
-- url     : https://prove2.me/submissions/041c6c34-c94c-463a-9cf1-fe0d7c41743c

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_cd.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Pr13Snd
import Theorems.hex_0c.hex_d1.Thm_GlobalTheory_Et_CovChar_Trip_pr13_fst
import Theorems.hex_d7.hex_17.Thm_GlobalTheory_Et_CovChar_Trip_pr13_snd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc (attr := simp)] GlobalTheory.Et.CovChar.Trip.pr13_fst
attribute [reassoc (attr := simp)] GlobalTheory.Et.CovChar.Trip.pr13_snd

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.Et
noncomputable section
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.CovChar GlobalTheory.Et.CovChar.Trip
variable {X Y : Scheme.{0}} (f : Y ⟶ X)
variable (R : Type) [CommRing R]
namespace GlobalTheory.Et.CovChar.Trip
theorem _root_.solution : d2 f R ≫ d1 f R = 0 := by
  simp only [d1, d2, Preadditive.sub_comp, Preadditive.add_comp, Preadditive.comp_sub, ← Functor.map_comp,
    pr13_fst, pr13_snd, pullback.condition]
  abel
end GlobalTheory.Et.CovChar.Trip
