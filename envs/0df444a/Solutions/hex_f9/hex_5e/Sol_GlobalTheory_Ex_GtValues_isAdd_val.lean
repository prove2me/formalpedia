-- Prove2me | solution 1 for GlobalTheory.Ex.GtValues.isAdd_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:54:05.567313+00:00
-- url     : https://prove2.me/submissions/73618ba0-7b53-4321-b25f-3936e859a530

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Theorems.hex_fa.hex_6d.Thm_GlobalTheory_Ex_GtValues_isAdd_pt
import Theorems.hex_d7.hex_8d.Thm_GlobalTheory_Ex_GtValues_toStkU_bijective
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_93.hex_5b.Thm_GlobalTheory_Ex_GtValues_theta_eq
import Theorems.hex_9a.hex_02.Thm_GlobalTheory_Ex_GtValues_pt_iff
import Theorems.hex_5d.hex_66.Thm_GlobalTheory_Ex_GtValues_c_eq
import Theorems.hex_9b.hex_a8.Thm_GlobalTheory_ToricData_isAdd_pt
import Theorems.hex_71.hex_b7.Thm_ReciprocityTheory_PGsh_Ainf_c_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.GtValues
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
variable {N : NumD F} (ν : NumOf D F N) (y : Sp F)
omit y
namespace GlobalTheory.Ex.GtValues
theorem _root_.solution {g g' g'' : GtPtF D F} {c c' c'' : N.Gt} (h : ν.Pt g c) (h' : ν.Pt g' c') (h'' : ν.Pt g'' c'') :
    GtPtF.IsAdd g g' g'' ↔ c'' = c * c' := by
  let y : Sp F := (⊥ : PrimeSpectrum F)
  obtain ⟨a, b⟩ := (pt_iff ν y _ _).1 h
  obtain ⟨a', b'⟩ := (pt_iff ν y _ _).1 h'
  obtain ⟨a'', b''⟩ := (pt_iff ν y _ _).1 h''
  rw [isAdd_pt (good ν y), NumD.Gt.ext_iff, funext_iff, ν.eX.surjective.forall]
  refine and_congr ?_ (forall_congr' fun χ => ?_)
  · rw [← a, ← a', ← a'', ← map_mul]; exact ν.eA.injective.eq_iff
  · have t := theta_eq ν y (N.c χ) c.b c'.b
    rw [c_eq, a, a'] at t
    rw [NumD.Gt.mul_s, eq_div_iff_mul_eq', ← (toStkU_bijective y).1.eq_iff, map_mul, map_mul, b, b', b'', t]
end GlobalTheory.Ex.GtValues
