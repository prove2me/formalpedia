-- Prove2me | solution 1 for GlobalTheory.NormFam.gaussNorm_eq_iSup_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:49:59.62649+00:00
-- url     : https://prove2.me/submissions/7fef3c61-2f1f-48b6-8184-802aacc6e5f5

import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_c8.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHomogeneousInvariantsNorms
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d1.hex_0a.Thm_GlobalTheory_Ex_ThetaDescent_finite_range
import Theorems.hex_7c.hex_cc.Thm_GlobalTheory_FiniteClasses_finite_range
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LineNorm MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.NormFam
variable {C : Type} [NormedField C]
namespace GlobalTheory.NormFam
theorem _root_.solution (p : Polynomial C) (n : ℕ) (hn : p.natDegree < n) :
    Polynomial.gaussNorm (NormedField.toAbsoluteValue C) 1 p = ⨆ i : Fin n, ‖p.coeff i‖ := by
  have hv : ∀ c : C, NormedField.toAbsoluteValue C c = ‖c‖ := fun c => rfl
  have hbdd : BddAbove (Set.range fun i : Fin n => ‖p.coeff i‖) := (Set.finite_range _).bddAbove
  apply le_antisymm
  · obtain ⟨i, hi⟩ := Polynomial.exists_eq_gaussNorm (NormedField.toAbsoluteValue C) 1 p
    rw [hi, hv, one_pow, _root_.mul_one]
    by_cases hin : i < n
    · exact le_ciSup hbdd ⟨i, hin⟩
    · have : p.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [this, norm_zero]
      exact Real.iSup_nonneg (fun _ => norm_nonneg _)
  · refine Real.iSup_le (fun i => ?_) (Polynomial.gaussNorm_nonneg _ _ zero_le_one)
    have := Polynomial.le_gaussNorm (NormedField.toAbsoluteValue C) p zero_le_one i
    rwa [hv, one_pow, _root_.mul_one] at this
end GlobalTheory.NormFam
