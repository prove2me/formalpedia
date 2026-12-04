-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DisoHm.glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:15:00.164404+00:00
-- url     : https://prove2.me/submissions/2fc57f10-1613-4802-85ae-a2640bb53fc5

import Mathlib
import Definitions.hex_c1.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulMPull
import Definitions.hex_aa.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLiftTensorCompatStatement
import Definitions.hex_95.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBiInf
import Theorems.hex_1c.hex_74.Thm_GlobalTheory_CompanionTheory_DisoHm_st_inf
import Theorems.hex_17.hex_16.Thm_CrystallineSemistableComparison_P_adj
import Theorems.hex_be.hex_51.Thm_CrystallineSemistableComparison_P_prism
import Theorems.hex_85.hex_3b.Thm_CrystallineSemistableComparison_P_pull_comp
import Theorems.hex_aa.hex_51.Thm_CrystallineSemistableComparison_Pb_Site_inU_hom
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_9b.hex_d7.Thm_GlobalTheory_CompanionTheory_DisoHm_cover_bij
import Theorems.hex_c0.hex_1a.Thm_GlobalTheory_CompanionTheory_DisoHm_inU_G
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Diso GlobalTheory.CompanionTheory.DisoHm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DisoHm
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)}
set_option maxHeartbeats 1000000
namespace GlobalTheory.CompanionTheory.DisoHm
theorem _root_.solution (h : OL l O) (U : Cov q) (s m : ℕ) (hQ : ∀ (𝒱 : Set X.Opens) T, TO q l s 𝒱 T → Good (l := l) T m)
    (hP : ∀ (𝒱 : Set X.Opens) T, St (⊤ : ObjectProperty (Thick (Lm h q m))) 𝒱 ((GF h (TO q l s 𝒱) m (hQ 𝒱)).obj T))
    (hloc : ∀ S : Finset U.ι, S.Nonempty → ∀ j, Function.Bijective
      ((gP h (TO q l s {⨅ α ∈ S, U.U α}) m (hQ _) (St ⊤ {⨅ α ∈ S, U.U α}) (hP _)).pull j)) (j : ℕ) :
    Function.Bijective ((gP h (TO q l s (Set.range U.U)) m (hQ _) (St ⊤ (Set.range U.U)) (hP _)).pull j) := by
  refine cover_bij (gP h (TO q l s (Set.range U.U)) m (hQ _) (St ⊤ (Set.range U.U)) (hP _))
    (fun α T => InU (U.U α) T.obj) (fun α T => InU (U.U α) T.obj) (fun α T T' φ hT => Site.inU_hom φ.hom hT)
    (fun α T T' φ hT => Site.inU_hom φ.hom hT) (fun T => ?_) (fun T => ?_) (fun α T hT => inU_G h T.obj m _ hT)
    (fun S hS j => ?_) j
  · obtain ⟨-, V, ⟨α, rfl⟩, hV⟩ := T.property
    exact ⟨α, hV⟩
  · obtain ⟨-, V, ⟨α, rfl⟩, hV⟩ := T.property
    exact ⟨α, hV⟩
  have h₁L : ∀ T, St (⊤ : ObjectProperty (Thick (Lm h q m))) {⨅ α ∈ S, U.U α} T →
      ∃ hp : St (⊤ : ObjectProperty (Thick (Lm h q m))) (Set.range U.U) T,
        capS (fun α (T : (St (⊤ : ObjectProperty (Thick (Lm h q m))) (Set.range U.U)).FullSubcategory) => InU (U.U α) T.obj) S ⟨T, hp⟩ :=
    fun T hT => ⟨((st_inf _ U S hS T).1 hT).1, ((st_inf _ U S hS T).1 hT).2⟩
  have h₁O : ∀ T, TO q l s {⨅ α ∈ S, U.U α} T → ∃ hp : TO q l s (Set.range U.U) T,
        capS (fun α (T : (TO q l s (Set.range U.U)).FullSubcategory) => InU (U.U α) T.obj) S ⟨T, hp⟩ :=
    fun T hT => ⟨((st_inf _ U S hS T).1 hT).1, ((st_inf _ U S hS T).1 hT).2⟩
  have aL := nestAdj h₁L (fun T => (st_inf _ U S hS T.obj.obj).2 ⟨T.obj.property, T.property⟩)
  have aO := nestAdj h₁O (fun T => (st_inf _ U S hS T.obj.obj).2 ⟨T.obj.property, T.property⟩)
  let rL : CH.Mor ((capS (fun α (T : (St (⊤ : ObjectProperty (Thick (Lm h q m))) (Set.range U.U)).FullSubcategory) => InU (U.U α) T.obj) S).ι ⋙
      (St (⊤ : ObjectProperty (Thick (Lm h q m))) (Set.range U.U)).ι ⋙ OMm h q m)
      ((St (⊤ : ObjectProperty (Thick (Lm h q m))) {⨅ α ∈ S, U.U α}).ι ⋙ OMm h q m) (RingHom.id O) :=
    CH.Mor.restrict _ (nestF h₁L)
  let rO : CH.Mor ((capS (fun α (T : (TO q l s (Set.range U.U)).FullSubcategory) => InU (U.U α) T.obj) S).ι ⋙
      sq (IdF.top (sP (TO q l s (Set.range U.U))).A) (stdI (TO q l s (Set.range U.U)) none ((l : O) ^ m)))
      (sq (IdF.top (sP (TO q l s {⨅ α ∈ S, U.U α})).A) (stdI (TO q l s {⨅ α ∈ S, U.U α}) none ((l : O) ^ m))) (RingHom.id O) :=
    CH.Mor.restrict _ (nestF h₁O)
  have bL : Function.Bijective (rL.pull j) := CrystallineSemistableComparison.P.adj _ _ _ aL j
  have bO : Function.Bijective (rO.pull j) := CrystallineSemistableComparison.P.adj _ _ _ aO j
  refine (Function.Bijective.of_comp_iff' bO _).1 ?_
  have e : ∀ x, rO.pull j ((morU (gP h (TO q l s (Set.range U.U)) m (hQ _) (St ⊤ (Set.range U.U)) (hP _))
      (U := capS (fun α T => InU (U.U α) T.obj) S) (U' := capS (fun α T => InU (U.U α) T.obj) S)
      fun T hT α hα => inU_G h T.obj m _ (hT α hα)).pull j x) =
      (gP h (TO q l s {⨅ α ∈ S, U.U α}) m (hQ _) (St ⊤ {⨅ α ∈ S, U.U α}) (hP _)).pull j (rL.pull j x) := by
    intro x
    refine ((CrystallineSemistableComparison.P.pull_comp (σ'' := RingHom.id O) _ rO j x).1).symm.trans
      (Eq.trans ?_ ((CrystallineSemistableComparison.P.pull_comp (σ'' := RingHom.id O) rL _ j x).1))
    refine CrystallineSemistableComparison.P.prism (σ := RingHom.id O) _ _ (𝟙 _) (fun T y => ?_) j x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (show GB (l := l) T.obj m from y)
    first
      | rfl
      | (simp only [NatTrans.id_app, CategoryTheory.Functor.map_id]; rfl)
  have e2 := funext e
  refine (show Function.Bijective (fun x => rO.pull j ((morU (gP h (TO q l s (Set.range U.U)) m (hQ _) (St ⊤ (Set.range U.U)) (hP _))
      (U := capS (fun α T => InU (U.U α) T.obj) S) (U' := capS (fun α T => InU (U.U α) T.obj) S)
      fun T hT α hα => inU_G h T.obj m _ (hT α hα)).pull j x)) from ?_)
  rw [e2]
  exact (hloc S hS j).comp bL
end GlobalTheory.CompanionTheory.DisoHm
