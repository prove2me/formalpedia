-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartLocBc.local_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:43:15.794613+00:00
-- url     : https://prove2.me/submissions/18225d35-63cf-4580-a131-d66534d044e2

import Mathlib
import Definitions.hex_c7.hex_0f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_OB
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Definitions.hex_c1.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ToH0BijectiveOfInitial
import Definitions.hex_57.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGood
import Definitions.hex_39.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartBcOfNe
import Definitions.hex_f3.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmorFrFrame
import Definitions.hex_79.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatOfEtalePoly
import Definitions.hex_9d.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeUniversal
import Definitions.hex_db.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeExpansion
import Definitions.hex_30.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedEnvelopeFiltrationQuotient
import Definitions.hex_e3.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StdSomeZero
import Theorems.hex_bc.hex_14.Thm_GlobalTheory_CompanionTheory_ChartLocBc_tens_of_ring
import Theorems.hex_ab.hex_05.Thm_GlobalTheory_CompanionTheory_ChartLocBc_std_some_top
import Theorems.hex_f9.hex_14.Thm_GlobalTheory_CompanionTheory_ChartLocBc_std_none_bot
import Theorems.hex_f9.hex_e1.Thm_GlobalTheory_CompanionTheory_ChartLocBc_ladder
import Theorems.hex_7d.hex_b5.Thm_GlobalTheory_CompanionTheory_ChartLocBc_leC_some
import Theorems.hex_c7.hex_36.Thm_GlobalTheory_CompanionTheory_ChartLocBc_leC_none
import Theorems.hex_29.hex_ab.Thm_GlobalTheory_CompanionTheory_ChartBc_chart_bc_of_ne
import Theorems.hex_c2.hex_d5.Thm_GlobalTheory_CompanionTheory_ChartFrames_smor_Fr_frame
import Theorems.hex_b8.hex_62.Thm_GlobalTheory_CompanionTheory_ChartMaps_good
import Theorems.hex_61.hex_c5.Thm_GlobalTheory_CompanionTheory_FlatChartP_exists_flat_chart
import Theorems.hex_7f.hex_28.Thm_GlobalTheory_CompanionTheory_LocBC_local_base_change
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartLocBc
namespace GlobalTheory.CompanionTheory.ChartLocBc
theorem _root_.solution : ∀ {O R R' : Type} [CommRing O] [CommRing R] [CommRing R'] [Algebra R R'] [Module.Flat R R'] {I : Ideal R}
    {I' : Ideal R'} {γ : DividedPowers I} {γ' : DividedPowers I'} {p : ℕ} (hp : p ≠ 0) (hn : IsNilpotent (p : R))
    {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I} {κ' : O →+* R' ⧸ I'}
    (m : NMor γ q κ γ' q κ' (algebraMap R R')) (hu : m.u = 𝟙 X) (hg : m.g = RingHom.id O) {V : X.Opens} {d : ℕ} (c : Coord q V d)
    (Q : ObjectProperty (Thick (nlFun γ p X q κ))) (Q' : ObjectProperty (Thick (nlFun γ' p X q κ')))
    (hQ : Q = St ⊤ {V}) (hQ' : Q' = St ⊤ {V}) (h : ∀ T, Q' T → Q ((m.mor p).functor.obj T))
    (ha : ∀ a : R', (m.smor Q Q' h).LeC a (oT Q) (oT Q')) (hb : ∀ a : R', (m.smor Q Q' h).LeC a (oB Q) (oB Q')) (j : ℕ),
    Tens R (N := fun _ : Unit => R') (M := fun _ => CH.H (sq (oT Q) (oB Q)) j) (M' := CH.H (sq (oT Q') (oB Q')) j)
      fun _ a x => ((m.smor Q Q' h).sqC a (ha a) (hb a)).pull j x := by
  intro O R R' _ _ _ _ _ I I' γ γ' p hp hn X q κ κ' m hu hg V d c Q Q' hQ hQ' h ha hb j
  subst hQ hQ'
  obtain ⟨c₀, -, -⟩ := GlobalTheory.CompanionTheory.FlatChartP.exists_flat_chart γ p hp hn q κ c
  obtain ⟨c', e, he, -, f, hf1, hf2⟩ := GlobalTheory.CompanionTheory.ChartBc.chart_bc_of_ne m hp hu hg c₀
  have g₀ := GlobalTheory.CompanionTheory.ChartMaps.good c₀
  have g' := GlobalTheory.CompanionTheory.ChartMaps.good c'
  have hV : ∀ T, St (γ := γ) (p := p) (q := q) (κ := κ) ⊤ {V} T → InU V T := by
    rintro T ⟨-, W, rfl, hW⟩
    exact hW
  have hV' : ∀ T, St (γ := γ') (p := p) (q := q) (κ := κ') ⊤ {V} T → InU V T := by
    rintro T ⟨-, W, rfl, hW⟩
    exact hW
  have hD : St (γ := γ) (p := p) (q := q) (κ := κ) ⊤ {V} c₀.D := ⟨trivial, V, rfl, c₀.inV⟩
  have hD' : St (γ := γ') (p := p) (q := q) (κ := κ') ⊤ {V} c'.D := ⟨trivial, V, rfl, c'.inV⟩
  have hFr := GlobalTheory.CompanionTheory.ChartFrames.smor_Fr_frame m c₀ c' g₀ g' _ _ h hV hD hV' hD' e he
  letI := c₀.D.i.toAlgebra
  exact GlobalTheory.CompanionTheory.LocBC.local_base_change (m.smor _ _ h) (polyS hp {V}) (polyS hp {V})
    (c₀.frame g₀ _ hV hD) (c'.frame g' _ hV' hD') (ObjectProperty.homMk e) hFr (fun _ => Function.injective_id) (ι := Unit) (fun _ => R')
    (fun _ => LinearMap.id) (fun _ r => stdI _ (some r) 0) (fun _ _ => stdI _ none 0)
    (fun r => stdI _ (some r) 0) (fun _ => stdI _ none 0) 0 (fun _ => ladder hp _) (ladder hp _)
    (fun _ n r' => leC_some m _ _ h n r') (fun _ n _ => leC_none m _ _ h n)
    (fun r' _ hr' => by
      refine tens_of_ring (B := c₀.D.B) (B' := c'.D.B) (algebraMap R R').toAlgebra inferInstance
        (Algebra.algebra_ext _ _ fun _ => rfl)
        (sqEquiv (stdI _ (some r') 0) (stdI _ none 0) (⟨c₀.D, hD⟩ : (St ⊤ {V}).FullSubcategory)
          (std_some_top _ _ hr' _) (std_none_bot _ _))
        (sqEquiv (stdI _ (some r') 0) (stdI _ none 0) (⟨c'.D, hD'⟩ : (St ⊤ {V}).FullSubcategory)
          (std_some_top _ _ hr' _) (std_none_bot _ _)).toAddEquiv
        c'.D.i e.φ f hf1 hf2 _ ?_
      intro n y
      exact Subtype.ext rfl) j
end GlobalTheory.CompanionTheory.ChartLocBc
