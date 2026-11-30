-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_Pb_Site_poly_all__af80d206028e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:13:57.026687+00:00
-- url     : https://prove2.me/submissions/8d1a00b3-c60b-4447-b3de-561d2c81a989

import Mathlib
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Definitions.hex_81.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeUniversalStatement
import Definitions.hex_72.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeExpansionStatement
import Definitions.hex_1b.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeFiltrationStatement
import Definitions.hex_af.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatCompEnvelopeAlgebraMapStatement
import Definitions.hex_55.hex_d8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_PolyAll
import Theorems.hex_e4.hex_33.Thm_GlobalTheory_T_divided_power_envelope_filtration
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
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GlobalTheory.PDA
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Site
namespace CrystallineSemistableComparison.Pb.Site
theorem _root_.solution : ∀ {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} (γ : DividedPowers I) (p : ℕ) (hp : p ≠ 0) {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of O)) (κ : O →+* R ⧸ I) (Q₀ : ObjectProperty (Thick (nlFun γ p X q κ))) (h : Q₀ = ⊤ ∨ Q₀ = FlatT)
    (𝒱 : Set X.Opens), ∃ Q : Poly (sP (St Q₀ 𝒱)), ∀ r : ℤ, Q.Crit (sFil _) r ∧ Q.Crit (fun _ => IdF.bot _) r ∧
      ∀ c : R, Q.Crit (fun r => stdI _ (some r) c) r ∧ Q.Crit (fun _ => stdI _ none c) r ∧ Q.Crit (fun _ => IdF.span _ c) r := by
  intro O R _ _ I γ p hp X q κ Q₀ h 𝒱
  refine ⟨polyAll hp Q₀ h 𝒱, fun r => ⟨?_, ?_, fun c => ⟨?_, ?_, ?_⟩⟩⟩
  · intro T b
    refine Iff.trans (GlobalTheory.T.divided_power_envelope_filtration T.obj.δ b r.toNat 0).1 (forall_congr' fun k => ?_)
    change _ ↔ b k ∈ fil T.obj.δ (r - k).toNat
    rw [show (r - k).toNat = r.toNat - k by omega]
    exact Iff.rfl
  · intro T b
    refine Iff.trans (GlobalTheory.T.divided_power_envelope_filtration T.obj.δ b 0 0).2.2.2 (forall_congr' fun k => ?_)
    change _ ↔ b k ∈ (⊥ : Ideal T.obj.B)
    rw [Ideal.mem_bot]
    exact Iff.rfl
  · intro T b
    refine Iff.trans (GlobalTheory.T.divided_power_envelope_filtration T.obj.δ b r.toNat (T.obj.i c)).2.1 (forall_congr' fun k => ?_)
    change _ ↔ b k ∈ fil T.obj.δ (r - k).toNat ⊔ Ideal.span {T.obj.i c}
    rw [show (r - k).toNat = r.toNat - k by omega]
    exact Iff.rfl
  · intro T b
    have e : ∀ (B : Type) [CommRing B] (a : B), (⊥ : Ideal B) ⊔ Ideal.span {a} = Ideal.span {a} := fun _ _ _ => bot_sup_eq _
    refine Iff.trans ?_ (Iff.trans (GlobalTheory.T.divided_power_envelope_filtration T.obj.δ b 0 (T.obj.i c)).2.2.1 (forall_congr' fun k => ?_))
    · change _ ∈ (⊥ : Ideal (pq T.obj.B).P) ⊔ Ideal.span {algebraMap T.obj.B (pq T.obj.B).P (T.obj.i c)} ↔ _
      rw [e]
      rfl
    · change _ ↔ b k ∈ (⊥ : Ideal T.obj.B) ⊔ Ideal.span {T.obj.i c}
      rw [e]
      exact Iff.rfl
  · intro T b
    exact (GlobalTheory.T.divided_power_envelope_filtration T.obj.δ b 0 (T.obj.i c)).2.2.1
end CrystallineSemistableComparison.Pb.Site
