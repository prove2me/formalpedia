-- Prove2me | solution 1 for GlobalTheory.BundleExt.square_of_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:02:03.378472+00:00
-- url     : https://prove2.me/submissions/8a5aa844-347d-4088-a5f5-37012befdeba

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_8a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompletedPointOfThickenings
import Definitions.hex_81.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericIsoAgreesOnCompletePointsStatement
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqClosedPointOfNotMemRange
import Definitions.hex_99.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsBundleIsoExtendingGeneric
import Theorems.hex_68.hex_a7.Thm_GlobalTheory_BundleExt_gw_comp
import Theorems.hex_cb.hex_c5.Thm_GlobalTheory_BundleExt_gw_chart
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_71.hex_c9.Thm_GlobalTheory_faithfullyFlat_stalkMap_of_flat
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BundleExt
open TopologicalSpace
variable {X₀ X Y : Scheme.{0}}
namespace GlobalTheory.BundleExt
theorem _root_.solution {S S' B B' T : Scheme.{0}} {M : LB B} {M' : LB B'} {L : LB Y} {L' : LB X} (hM : M.IsLB)
    (hM' : M'.IsLB) {β : B' ⟶ B} {p : S ⟶ B} {p' : S' ⟶ B'} {a : S ⟶ Y} {a' : S' ⟶ X} {ψ : X ⟶ Y} {t : S' ⟶ S}
    (hψ : a' ≫ ψ = t ≫ a) (u : LB.Iso M' (M.pull β)) {w : LB.Iso (L.pull a) (M.pull p)} (hw : w.IsGen)
    {w' : LB.Iso (L'.pull a') (M'.pull p')} (hw' : w'.IsGen) {wL : LB.Iso L' (L.pull ψ)} (hwL : wL.IsGen)
    (hp : p' ≫ β = t ≫ p) (g' : T ⟶ X) [Flat g'] (g : T ⟶ Y) (j₀ : L.ι) (k₀ : L'.ι) (v : Γ(T, ⊤)ˣ)
    (hk₀ : ⊤ ≤ g' ⁻¹ᵁ L'.U k₀) (hj₀ : ⊤ ≤ g ⁻¹ᵁ L.U j₀)
    (hg : ∀ (Z : Scheme.{0}) (ρ : Z ⟶ T) (r : Z ⟶ S'), r ≫ a' = ρ ≫ g' → r ≫ t ≫ a = ρ ≫ g)
    (hv : ∀ (Z : Scheme.{0}) (ρ : Z ⟶ T) (z : Z), ψ (g' (ρ z)) ∈ L.U j₀ → g' (ρ z) ∈ L'.U k₀ →
      Geo.Tor.gw wL (ρ ≫ g') z j₀ k₀ = gm ρ z ⊤ v)
    (H : ∀ (Z : Scheme.{0}) (ρ : Z ⟶ T) (r : Z ⟶ S') (z : Z) (m : M.ι) (m' : M'.ι), r ≫ a' = ρ ≫ g' →
      β (p' (r z)) ∈ M.U m → p' (r z) ∈ M'.U m' → a (t (r z)) ∈ L.U j₀ → a' (r z) ∈ L'.U k₀ →
      Geo.Tor.gw u (r ≫ p') z m m' * Geo.Tor.gw w' r z m' (fun _ => k₀) =
        Geo.Tor.gw w (r ≫ t) z m (fun _ => j₀) * gm ρ z ⊤ v)
    {Z : Scheme.{0}} (r : Z ⟶ S') (z : Z) (hz : a' (r z) ∈ Set.range g') (m : M.ι) (m' : M'.ι) (j : L.ι)
    (k : L'.ι) (hm : β (p' (r z)) ∈ M.U m) (hm' : p' (r z) ∈ M'.U m') (hj : a (t (r z)) ∈ L.U j)
    (hk : a' (r z) ∈ L'.U k) :
    Geo.Tor.gw u (r ≫ p') z m m' * Geo.Tor.gw w' r z m' (fun _ => k) =
      Geo.Tor.gw w (r ≫ t) z m (fun _ => j) * Geo.Tor.gw wL (r ≫ a') z j k := by
  have e₁ : ∀ x, ψ (a' x) = a (t x) := fun x => congrArg (fun f => f x) hψ
  have e₂ : ∀ x, β (p' x) = p (t x) := fun x => congrArg (fun f => f x) hp
  obtain ⟨y, hy⟩ := hz
  obtain ⟨z, rfl, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := r ≫ a') (g := g') z y hy.symm
  have hc : (pullback.fst (r ≫ a') g' ≫ r) ≫ a' = pullback.snd (r ≫ a') g' ≫ g' := by
    rw [Category.assoc, pullback.condition]
  refine Units.map_injective (f := ((pullback.fst (r ≫ a') g').stalkMap z).hom.toMonoidHom)
    (faithfullyFlat_stalkMap_of_flat _ z).injective ?_
  rw [map_mul, map_mul, gw_comp u _ z (r ≫ p') m m' hm hm', gw_comp w' _ z r m' _ hm' (mem_pull.2 hk),
    gw_comp w _ z (r ≫ t) m _ ((e₂ _).symm ▸ hm :) (mem_pull.2 hj),
    gw_comp wL _ z (r ≫ a') j k ((e₁ _).symm ▸ hj :) hk, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  change β (p' ((pullback.fst (r ≫ a') g' ≫ r) z)) ∈ _ at hm
  change p' ((pullback.fst (r ≫ a') g' ≫ r) z) ∈ _ at hm'
  change a (t ((pullback.fst (r ≫ a') g' ≫ r) z)) ∈ _ at hj
  change a' ((pullback.fst (r ≫ a') g' ≫ r) z) ∈ _ at hk
  generalize pullback.fst (r ≫ a') g' ≫ r = s at hc hm hm' hj hk ⊢
  generalize pullback.snd (r ≫ a') g' = ρ at hc
  have e₃ : a' (s z) = g' (ρ z) := congrArg (fun f => f z) hc
  have e₄ : a (t (s z)) = g (ρ z) := congrArg (fun f => f z) (hg _ ρ s hc)
  have hk' : a' (s z) ∈ L'.U k₀ := by rw [e₃]; exact hk₀ trivial
  have hj' : a (t (s z)) ∈ L.U j₀ := by rw [e₄]; exact hj₀ trivial
  have hm₂ : p (t (s z)) ∈ M.U m := by rw [← e₂]; exact hm
  have h₁ := H _ ρ s z m m' hc hm hm' hj' hk'
  have h₂ := hv _ ρ z (by rw [← e₃, e₁]; exact hj') (by rw [← e₃]; exact hk')
  have h₃ := (isGen_iff wL).1 hwL _ (s ≫ a') z j j₀ k k₀ (by show ψ (a' (s z)) ∈ _; rw [e₁]; exact hj)
    (by show ψ (a' (s z)) ∈ _; rw [e₁]; exact hj') hk hk'
  rw [← hc] at h₂
  rw [h₃, h₂, gw_chart hM' hw' s z m' k k₀ hm' hk hk', gw_chart hM hw (s ≫ t) z m j j₀ hm₂ hj hj',
    mul_left_comm, h₁, Category.assoc s a' ψ, hψ, Category.assoc s t a]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel
end GlobalTheory.BundleExt
