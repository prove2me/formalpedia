-- Prove2me | solution 1 for GlobalTheory.FlagAmple.PlkLoc.prod_ite_lt
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T21:05:12.341522+00:00
-- url     : https://prove2.me/submissions/1494b76d-3044-46fc-bb47-dd63b705d815

import Mathlib
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNonzeroLocusSecOfRat
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerFunctionRegularAtPoint
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagAmple GlobalTheory.FlagAmple.PlkLoc
open GlobalTheory.Cartier.CartierDiv
theorem _root_.solution {M : Type} [CommMonoid M] {n : ℕ} (i : Fin n) (f : Fin n → M) :
    (∏ a : Fin n, if (a : ℕ) < (i : ℕ) then f a else 1) =
      ∏ a : Fin (i : ℕ), f (Fin.castLE i.2.le a) := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  symm
  refine Finset.prod_bij (fun a _ => Fin.castLE i.2.le a) ?_ ?_ ?_ ?_
  · intro a _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact a.2
  · intro a _ b _ h
    simpa [Fin.ext_iff] using h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨⟨b, hb⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro a _
    rfl
