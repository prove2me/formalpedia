-- Prove2me | solution 1 for GlobalTheory.HermLB.isometric_pow_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:13:59.373425+00:00
-- url     : https://prove2.me/submissions/c7dcdb20-4a69-446b-b19c-3d0de5cf02fd

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_35.hex_3d.Thm_P2M_GlobalTheory_Weight_zpow___49dc4175e59e
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.CechPic GlobalTheory.Points GlobalTheory.ChartGlue
open GlobalTheory
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k} {q : Y ⟶ Sp k} {σ : k →+* ℂ}
open GlobalTheory.HermLB
variable {L M N L' M' : HermLB p}
variable (L M N)
namespace GlobalTheory.HermLB
theorem _root_.solution (m : ℕ) : (L.pow (m + 1)).Isometric ((L.pow m).tens L) :=
  isometric_of_chart (fun j => (j, j PUnit.unit)) (fun _ _ h => ⟨h, Set.mem_iInter.1 h PUnit.unit⟩)
    (fun x j j' h h' => by
      refine (gm_linComb L.B _ _ (𝟙 X) x j j' h h').trans (Eq.trans ?_
        ((gm_tens (lbPow L.B m) L.B (𝟙 X) x (j, j PUnit.unit) (j', j' PUnit.unit)
          ⟨h, Set.mem_iInter.1 h PUnit.unit⟩ ⟨h', Set.mem_iInter.1 h' PUnit.unit⟩).trans
          (congrArg (· * _) (gm_linComb L.B _ _ (𝟙 X) x j j' h h'))).symm)
      rw [Fintype.prod_unique, Fintype.prod_unique, Nat.cast_succ, zpow_add_one]
      rfl)
    fun σ j y _ => ((congrArg (· + _) ((L.φ σ).zpow_φ _ j y)).trans (by push_cast; ring)).trans
      ((L.φ σ).zpow_φ _ j y).symm
end GlobalTheory.HermLB
