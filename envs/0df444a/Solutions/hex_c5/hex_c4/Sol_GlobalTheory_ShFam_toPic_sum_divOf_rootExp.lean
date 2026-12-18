-- Prove2me | solution 1 for GlobalTheory.ShFam.toPic_sum_divOf_rootExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T21:55:50.475601+00:00
-- url     : https://prove2.me/submissions/4f609173-a6a9-4579-bd55-85ef31907d25

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_e4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatSectionIsFlatStatement
import Definitions.hex_1e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootDivisorSumTrivial
import Theorems.hex_75.hex_54.Thm_GlobalTheory_ShFam_sum_divOf_rootExp_eq_principal
import Theorems.hex_42.hex_cf.Thm_GlobalTheory_Cartier_toPic_principal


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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} (Φ : s.Flag)
namespace GlobalTheory.ShFam
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag)
    (k : s.Comp) (τ : D.what₂.Tau), toPic (∑ i : Fin N, divOf (Φ.C k) (rootExp S (τ, i))) = 0 := by
  intro D A N j S κ s Φ k τ
  obtain ⟨g, hg⟩ := sum_divOf_rootExp_eq_principal Φ k τ
  rw [hg]
  exact toPic_principal g
end GlobalTheory.ShFam
