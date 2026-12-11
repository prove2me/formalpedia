-- Prove2me | solution 2 for GlobalTheory.GenPt.injective_of_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-11T05:01:15.894139+00:00
-- url     : https://prove2.me/submissions/9a02ee46-7d66-4385-9e47-cbcb032e650c

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_db.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericPointOfFlatLocal
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_a5.Thm_GlobalTheory_FieldPull_Exact_over
import Theorems.hex_9f.hex_d3.Thm_GlobalTheory_HolHom_IsDerivAt_over
import Theorems.hex_23.hex_7e.Thm_GlobalTheory_SecRingIso_Corresp_over
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_b0.hex_4c.Thm_GlobalTheory_ZJ_TestNorm_IsLift_over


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
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.GenPt
namespace GlobalTheory.GenPt
theorem _root_.solution {A R : Type} [CommRing A] [IsDomain A] [CommRing R] [IsDomain R]
    (φ : A →+* R) (hφ : φ.Flat) : Function.Injective φ := by
  letI := φ.toAlgebra
  haveI : Module.Flat A R := hφ
  rw [injective_iff_map_eq_zero]
  by_contra hne
  push_neg at hne
  obtain ⟨a, ha, ha0⟩ := hne
  have hlt : (⊥ : Ideal A) < (⊥ : Ideal R).under A := by
    refine lt_of_le_of_ne bot_le fun h => ha0 ?_
    have : a ∈ (⊥ : Ideal R).under A := by
      rw [Ideal.under, Ideal.mem_comap]; exact (Ideal.mem_bot).2 ha
    rw [← h] at this
    exact (Ideal.mem_bot).1 this
  obtain ⟨P, hP, -, hPo⟩ := Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt (p := ⊥) (⊥ : Ideal R) hlt
  have hPb : P = ⊥ := le_bot_iff.1 hP
  subst hPb
  exact hlt.ne (hPo.over)
end GlobalTheory.GenPt
