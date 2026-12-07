-- Prove2me | solution 1 for GlobalTheory.T.inv_place_norm_product_mem_coefficient_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:48:23.816486+00:00
-- url     : https://prove2.me/submissions/6d1afbf7-6713-478b-b9ff-d8e7e10b26fb

import Mathlib
import Definitions.hex_7b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvPlaceNormProductMemCoefficientRing
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_69.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvPlaceNormProductMemCoefficientRingStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a3.hex_6f.Thm_GlobalTheory_NormUnit_normProd_inv_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (ρ : Setup D.ntw) (i : D.ntw.Tw) (b : Bool) (Q : Finset (Pl D.host.E)), Disjoint Q (D.ntw.S0 i) → ((normProd Q : ℕ) : ℂ)⁻¹ ∈ (ρ.eO i b).range := by
  first | exact @GlobalTheory.NormUnit.normProd_inv_mem | exact GlobalTheory.NormUnit.normProd_inv_mem | (intros; apply GlobalTheory.NormUnit.normProd_inv_mem <;> assumption)
end _root_.GlobalTheory.T
