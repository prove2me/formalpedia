-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.TowerAx.mulTot_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:33:11.139162+00:00
-- url     : https://prove2.me/submissions/d367f9e8-6875-4bdb-934e-36c088747b3d

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_08.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomLocBijectiveGrSum
import Definitions.hex_5d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetSum
import Definitions.hex_8c.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulEqZeroOfMem
import Definitions.hex_05.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingOperatorsUniformCokernel
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
variable {ι : Type} [LinearOrder ι] {R : Type} [CommRing R] {g : ℕ} {ρ : Fin g → R}
  {T : ℕ → ℤ → Finset ι → Type} [∀ e t S, AddCommGroup (T e t S)] [∀ e t S, Module R (T e t S)]
  {res : ∀ e t (S S' : Finset ι), S ⊆ S' → T e t S →ₗ[R] T e t S'}
  {p : ∀ e t S, T (e + 1) t S →ₗ[R] T e t S}
  {mm : ι → ∀ e t S, T e t S →ₗ[R] T e (t + 1) S}
open GlobalTheory.CompanionTheory.FormalAlg.Lift.TowerAx
variable (hc : ∀ e S, OperatorsCommute (ι := ι) (R := R) (A := fun t => T e t S)
  fun j t => mm j e t S)
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift.TowerAx
theorem _root_.solution (H : TowerAx ρ res p mm) (e : ℕ) (S : Finset ι) (hS : S.Nonempty) (r : R)
    (hr : r ∈ Ideal.span (Set.range ρ) ^ (e + 1)) (t : ℤ) (y : T (e + 1) t S) :
    H.mulTot hc e S hS r hr (GrSum.of (hc (e + 1) S) t y) =
      (H.ops hc S).of e t (H.mulKer e t S hS r hr y) :=
  DirectSum.toAddMonoid_of (β := fun t => T (e + 1) t S)
    (fun t => ((H.ops hc S).of e t).comp (H.mulKer e t S hS r hr).toAddMonoidHom) t y
end GlobalTheory.CompanionTheory.FormalAlg.Lift.TowerAx
