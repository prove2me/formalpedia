-- Prove2me | solution 1 for PositivityTheory.HtPt.Twomega.tower_omega
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:03:01.285201+00:00
-- url     : https://prove2.me/submissions/9ec61350-870a-4ad1-916a-13b27ba4b3d9

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_fc.hex_8b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Twomega
import Theorems.hex_0f.hex_6e.Thm_PositivityTheory_HtPt_Twomega_toOmega_bijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi
namespace PositivityTheory.HtPt.Twomega
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [IsDomain O] [Algebra O C] (hv : v.Integers O) (hp : v (p : C) < 1) (hO : IsAdicComplete (Ideal.span {(p : O)}) O) (La : Type) [AddCommGroup La] [Module.Free ℤ La] [Module.Finite ℤ La] (L : Type) [AddCommGroup L] [Module O L] (X : OrdTower p O La L) [Module.Free O L] [Module.Finite O L] (G : PDivGroup p O) (e : ∀ n, G.A n ≃ₐ[O] X.A n) (τ : La →+ G.Tate) (hre : X.Realises G e τ), ∃ j : G.omega ≃ₗ[O] Module.Dual O L, (∀ (χ : G.dual.Tate) n, X.der n (e n (charElem χ n)).1 (j (dlog G χ))) ∧ ∀ (φ : La →+ La) (dφ : L →ₗ[O] L) (f : G ⟶ G), X.Acts φ dφ → (∀ n (g : G.A n) (a : La), (e n (f.app n g)).1 (lev p n a) = (e n g).1 (lev p n (φ a))) → ∀ w, j (omegaMap G G f w) = j w ∘ₗ dφ := by
  intro p _ C _ _ _ v O _ _ _ hv hp hO La _ _ _ L _ _ X _ _ G e τ hre
  let k := LinearEquiv.ofBijective _ (PositivityTheory.HtPt.Twomega.toOmega_bijective hO hre)
  have hk : ∀ (ω : G.omega) n, ω.1 n = PositivityTheory.HtPt.Twomega.cls e n (k.symm ω) := fun ω n =>
    congrArg (fun x : G.omega => x.1 n) (k.apply_symm_apply ω).symm
  refine ⟨k.symm, fun χ n => ?_, fun φ dφ f hφ hf ω => ?_⟩
  · exact (PositivityTheory.HtPt.Twomega.dUnit_eq_cls hre n _ _).1 (hk (dlog G χ) n)
  · rw [LinearEquiv.symm_apply_eq]
    refine Subtype.ext (funext fun n => ?_)
    obtain ⟨a, ha⟩ := PositivityTheory.HtPt.Twomega.exists_der e n (k.symm ω)
    rw [omegaMap_val, hk ω n, ← (PositivityTheory.HtPt.Twomega.dUnit_eq_cls hre n a _).2 ha, PDiv.cotMap_d]
    exact (PositivityTheory.HtPt.Twomega.dUnit_eq_cls hre n _ _).2 ((hφ n _ _ (hf n a)).2 _ ha)
end PositivityTheory.HtPt.Twomega
