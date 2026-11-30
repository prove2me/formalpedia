-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.TowerAx.isGradedMap_resTot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:45:02.749512+00:00
-- url     : https://prove2.me/submissions/5b8fc826-1c1e-4025-a47d-8383cadf75fe

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_08.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomLocBijectiveGrSum
import Definitions.hex_5d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetSum
import Definitions.hex_8c.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulEqZeroOfMem
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_37.hex_b4.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_BiOps_isGradedMap_map
import Theorems.hex_31.hex_76.Thm_GlobalTheory_GrSum_isGradedMap_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
variable {ι : Type} [LinearOrder ι] {R : Type} [CommRing R] {g : ℕ} (ρ : Fin g → R)
  {T : ℕ → ℤ → Finset ι → Type} [∀ e t S, AddCommGroup (T e t S)] [∀ e t S, Module R (T e t S)]
  (res : ∀ e t (S S' : Finset ι), S ⊆ S' → T e t S →ₗ[R] T e t S')
  (p : ∀ e t S, T (e + 1) t S →ₗ[R] T e t S)
  (mm : ι → ∀ e t S, T e t S →ₗ[R] T e (t + 1) S)
variable {ρ res p mm}
open GlobalTheory.CompanionTheory.FormalAlg.Lift.TowerAx
variable (H : TowerAx ρ res p mm)
include H
variable (hc : ∀ e S, OperatorsCommute (ι := ι) (R := R) (A := fun t => T e t S)
  fun j t => mm j e t S)
omit H
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift.TowerAx
theorem _root_.solution (H : TowerAx ρ res p mm) (hc : ∀ e S, OperatorsCommute (ι := ι)
    (R := R) (A := fun t => T e t S) fun j t => mm j e t S) {S S' : Finset ι} (h : S ⊆ S') :
    IsGradedMap (H.ops hc S).grading (H.ops hc S').grading (H.resTot hc S S' h) :=
  BiOps.isGradedMap_map (H.ops hc S) (H.ops hc S') (fun e t => H.resK e t h)
    (fun j e t a => H.resK_xK j e t h a) (fun l e t a => H.resK_yK l e t h a)
end GlobalTheory.CompanionTheory.FormalAlg.Lift.TowerAx
