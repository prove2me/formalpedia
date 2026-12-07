-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Published.complexMultiplicationJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:40:44.957517+00:00
-- url     : https://prove2.me/submissions/407b201b-3cf8-48e2-b82a-b0dee30f5134

import Mathlib
import Definitions.hex_ec.hex_d2.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_ComplexMultiplicationJPremises
import Definitions.hex_df.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassField
import Definitions.hex_eb.hex_97.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ComplexMultiplicationJacquetShalika
import Theorems.hex_bf.hex_ab.Thm_GlobalTheory_CompanionTheory_Published_latticeCurve_j
import Theorems.hex_af.hex_08.Thm_GlobalTheory_CompanionTheory_Published_isHilbertClassField_hilbertClassField
import Theorems.hex_26.hex_36.Thm_GlobalTheory_CompanionTheory_Published_isArtinMap_hilbertClassFieldArtinEquiv
import Theorems.hex_4f.hex_61.Thm_GlobalTheory_CompanionTheory_Published_lattice_eq_idealLattice
import Theorems.hex_c5.hex_7d.Thm_GlobalTheory_CompanionTheory_Published_latticeEnd_eq_cmRing
import Theorems.hex_1b.hex_d6.Thm_GlobalTheory_latticeCurve_j
import Theorems.hex_05.hex_16.Thm_GroundTheory_Global_Elliptic_adjoin_j_curve_eq_hilbertClassField
import Theorems.hex_6c.hex_16.Thm_GroundTheory_Global_Elliptic_hilbertClassFieldArtinEquiv_apply_j_weierstrassCurve
import Theorems.hex_56.hex_c3.Thm_GroundTheory_Global_Elliptic_idealLattice_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Published
namespace GlobalTheory.CompanionTheory.Published
theorem _root_.solution : GlobalTheory.Published.ComplexMultiplicationJSt := by
  intro K _ _ _ _ hK
  refine ⟨hilbertClassField K ℂ, hilbertClassFieldArtinEquiv K ℂ,
    isHilbertClassField_hilbertClassField, isArtinMap_hilbertClassFieldArtinEquiv, ?_, ?_⟩
  · intro 𝔞 L hL
    rw [latticeCurve_j]
    exact adjoin_j_curve_eq_hilbertClassField hK
      (CMCurve.ofLattice (algebraMap K ℂ) L (latticeEnd_eq_cmRing hK hL))
  · intro 𝔞 𝔟 L L' hL hL' x hx
    have hE := latticeEnd_eq_cmRing hK hL
    have hlat : L'.lattice = idealLattice (algebraMap K ℂ) ↑𝔟⁻¹ * L.lattice := by
      rw [lattice_eq_idealLattice hL', lattice_eq_idealLattice hL, Units.val_mul, idealLattice_mul]
    rw [latticeCurve_j] at hx ⊢
    have hx' : x = ⟨(weierstrassCurve L).j, j_weierstrassCurve_mem_hilbertClassField hK L hE⟩ :=
      Subtype.ext hx
    rw [hx']
    exact hilbertClassFieldArtinEquiv_apply_j_weierstrassCurve hK L L' hE 𝔟 hlat
end GlobalTheory.CompanionTheory.Published
