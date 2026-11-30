-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.prod_dual_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:34:20.363594+00:00
-- url     : https://prove2.me/submissions/0f98518d-f72b-4c71-898f-4c627ef0bbfa

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Theorems.hex_15.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_Lat_IsVBOn_dual
import Theorems.hex_05.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_unitAt_prod
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
open HodgeDeterminantLattice
variable {Ω : Type} [Field Ω] {X : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
theorem _root_.solution {L : Lat ξ Ω} {q : Cpt ξ} {t δ : Ω} (ht : t ≠ 0) (hδ : δ⁻¹ ∈ regAt ξ q)
    (h : L q = Submodule.span (regAt ξ q) {t}) : L.prod L.dual q = latH (regAt ξ q) δ t := by
  ext y
  change y.1 ∈ L q ∧ (∀ e ∈ L q, y.2 e ∈ regAt ξ q) ↔ _
  rw [mem_latH, h]
  simp only [mem_span_iff ht]
  refine and_congr_right fun h1 => ?_
  have h3 : y.1 / t / δ ∈ regAt ξ q := by rw [div_eq_mul_inv _ δ]; exact mul_mem h1 hδ
  constructor
  · intro hφ
    refine sub_mem h3 ?_
    rw [← dual_apply]
    exact hφ t (by simp [ht, one_mem])
  · intro hφ e he
    convert mul_mem he (sub_mem h3 hφ) using 1
    rw [dual_apply y.2 e]; field_simp; ring
end GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
