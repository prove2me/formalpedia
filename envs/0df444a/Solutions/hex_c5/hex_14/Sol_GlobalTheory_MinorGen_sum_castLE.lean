-- Prove2me | solution 1 for GlobalTheory.MinorGen.sum_castLE
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T00:34:17.834497+00:00
-- url     : https://prove2.me/submissions/fb742087-e2bf-454a-be8d-58f1162cebc9

import Mathlib
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNonzeroLocusSecOfRat
import Definitions.hex_07.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerNonzeroIffIndependent
import Definitions.hex_fe.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerFunctionGeneratesAtPoint
import Theorems.hex_dc.hex_ff.Thm_Formalism_L2_Pj_sum_castLE
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
noncomputable section
open GlobalTheory GlobalTheory.MinorGen
theorem _root_.solution {M : Type*} [AddCommMonoid M] {n i : ℕ} (h : i ≤ n) (F : Fin n → M)
    (hF : ∀ b : Fin n, i ≤ (b : ℕ) → F b = 0) : ∑ b, F b = ∑ j : Fin i, F (Fin.castLE h j) := by
  rw [show ∑ a : Fin i, F (Fin.castLE h a) = ∑ a ∈ Finset.univ.map (Fin.castLEEmb h), F a from by
    rw [Finset.sum_map]; first | rfl | simp]
  exact (Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => hF a (by
    by_contra hlt; push_neg at hlt
    exact ha (Finset.mem_map.mpr ⟨⟨a, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)))).symm
