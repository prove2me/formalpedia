-- Prove2me | solution 1 for GlobalTheory.LinDescent.descend_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:33:10.128438+00:00
-- url     : https://prove2.me/submissions/faf913a4-70e3-45ae-a580-2406775ef00b

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_65.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDescentOfIsReduced
import Definitions.hex_5c.hex_56.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsDescentSymmetricLinearisedBundle
import Theorems.hex_45.hex_79.Thm_GlobalTheory_LinDescent_LocTransitive_exists_descend_unit
import Theorems.hex_15.hex_03.Thm_GlobalTheory_LinDescent_isGen_of_flat
import Theorems.hex_ea.hex_5f.Thm_GlobalTheory_LinDescent_mem_twist
import Theorems.hex_d4.hex_b5.Thm_GlobalTheory_LinDescent_uv_trans
import Theorems.hex_b8.hex_8f.Thm_GlobalTheory_LinDescent_val_eq_uv
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LinDescent
open AlgebraicGeometry CategoryTheory Limits
open TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X Y : Scheme.{0}} {L : LB X} {C : Type} {t : C → (X ⟶ X)} {π : X ⟶ Y}
namespace GlobalTheory.LinDescent
theorem _root_.solution [Flat π] [Surjective π] [QuasiCompact π] (hL : L.IsLB)
    (hπ : ∀ c, t c ≫ π = π) (h : LocTransitive t π) {u : ∀ c, LB.Gen (twist L (t c))}
    {M : LB Y} {w : LB.Iso L (M.pull π)} (hw : w.IsGen) (hc : Compat u w)
    {ν : X ⟶ X} {ν' : Y ⟶ Y} (hν : ν ≫ π = π ≫ ν') (σ : C → C)
    (hσ : ∀ c, t c ≫ ν = ν ≫ t (σ c)) {j : LB.Gen (twist L ν)} (hj : j.IsGen)
    (huj : ∀ c (Z : Scheme.{0}) (r : Z ⟶ X) (z : Z) J, Good L z J →
      val (u c) r z J * val j (r ≫ t c) z J = val j r z J * val (u (σ c)) (r ≫ ν) z J) :
    LBIso M (M.pull ν') := by
  have hw' := (isGen_iff w).1 hw
  have hν₁ : ∀ {Z : Scheme.{0}} (r : Z ⟶ X), (r ≫ ν) ≫ π = (r ≫ π) ≫ ν' := fun r => by
    rw [Category.assoc, Category.assoc, hν]
  have hν₂ : ∀ x, π (ν x) = ν' (π x) := fun x => congrArg (fun q : X ⟶ Y => q x) hν
  have hπ₂ : ∀ c x, π (t c x) = π x := fun c x => congrArg (fun q : X ⟶ Y => q x) (hπ c)
  have tr : ∀ (Z : Scheme.{0}) (r : Z ⟶ X) (z : Z) y₁ y₁' y₂ y₂' i k i' k',
      ν' (π (r z)) ∈ M.U y₁ → ν' (π (r z)) ∈ M.U y₁' → π (r z) ∈ M.U y₂ → π (r z) ∈ M.U y₂' →
      r z ∈ L.U i → ν (r z) ∈ L.U k → r z ∈ L.U i' → ν (r z) ∈ L.U k' →
      gw w (r ≫ ν) z y₁ k * (gw w r z y₂ i)⁻¹ * (uv j r z i k)⁻¹ =
        gg M ((r ≫ π) ≫ ν') z y₁ y₁' * (gg M (r ≫ π) z y₂ y₂')⁻¹ *
        (gw w (r ≫ ν) z y₁' k' * (gw w r z y₂' i')⁻¹ * (uv j r z i' k')⁻¹) :=
    fun Z r z y₁ y₁' y₂ y₂' i k i' k' a a' b b' hi hk hi' hk' => by
      rw [hw' Z (r ≫ ν) z y₁ y₁' k k' ((hν₂ _).symm ▸ a :) ((hν₂ _).symm ▸ a' :) hk hk',
        hw' Z r z y₂ y₂' i i' b b' hi hi', uv_trans hj r z hi hk hi' hk', hν₁]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
  have H : ∀ y₁ y₂, ∃ g : Γ(Y, (M.pull ν').U (fun _ => y₁) ⊓ M.U y₂)ˣ,
      ∀ (Z : Scheme.{0}) (r : Z ⟶ X) (z : Z) i k, ν' (π (r z)) ∈ M.U y₁ → π (r z) ∈ M.U y₂ →
        r z ∈ L.U i → ν (r z) ∈ L.U k → gm (r ≫ π) z _ g =
          gw w (r ≫ ν) z y₁ k * (gw w r z y₂ i)⁻¹ * (uv j r z i k)⁻¹ := fun y₁ y₂ => by
    let V : Y.Opens := (M.pull ν').U (fun _ => y₁) ⊓ M.U y₂
    let O : L.ι × L.ι → X.Opens := fun p =>
      π ⁻¹ᵁ V ⊓ LB.wchart L (K := Fin 2) ![𝟙 X, ν] ![p.1, p.2]
    have l₁ : ∀ p, O p ≤ ν ⁻¹ᵁ ((M.pull π).U (fun _ => y₁) ⊓ L.U p.2) := fun p x hx =>
      ⟨mem_pull.2 ((hν₂ x).symm ▸ mem_pull.1 hx.1.1 :), (mem_twist.1 hx.2).2⟩
    have l₂ : ∀ p, O p ≤ (M.pull π).U (fun _ => y₂) ⊓ L.U p.1 := fun p x hx =>
      ⟨mem_pull.2 hx.1.2, (mem_twist.1 hx.2).1⟩
    let a : ∀ p, Γ(X, O p)ˣ := fun p => res (l₁ p) (pullU ν _ (w.s (fun _ => y₁, p.2))) *
      (res (l₂ p) (w.s (fun _ => y₂, p.1)))⁻¹ * (res inf_le_right (j.s ![p.1, p.2]))⁻¹
    have v : ∀ (Z : Scheme.{0}) (r : Z ⟶ X) (z : Z) p, r z ∈ O p → gm r z (O p) (a p) =
        gw w (r ≫ ν) z y₁ p.2 * (gw w r z y₂ p.1)⁻¹ * (uv j r z p.1 p.2)⁻¹ :=
      fun Z r z p hz => (map_mul _ _ _).trans (congrArg₂ (· * ·) ((map_mul _ _ _).trans
        (congrArg₂ (· * ·) ((gm_res r z (l₁ p) hz _).trans (gm_pull r ν z
          ((M.pull π).U (fun _ => y₁) ⊓ L.U p.2) (l₁ p hz) _))
          ((map_inv _ _).trans (congrArg _ (gm_res r z (l₂ p) hz _)))))
        ((map_inv _ _).trans (congrArg _ (gm_res r z inf_le_right hz _))))
    obtain ⟨g, hg⟩ := h.exists_descend_unit V O (fun _ => inf_le_left) (fun x hx => by
      obtain ⟨i, hi⟩ := exists_chart hL x
      obtain ⟨k, hk⟩ := exists_chart hL (ν x)
      exact ⟨(i, k), hx, mem_twist.2 ⟨hi, hk⟩⟩) a (fun p q x hp hq => by
      have a₁ : ν' (π x) ∈ M.U y₁ := mem_pull.1 hp.1.1
      have hp' := mem_twist.1 hp.2
      have hq' := mem_twist.1 hq.2
      have e := tr _ (𝟙 X) x y₁ y₁ y₂ y₂ p.1 p.2 q.1 q.2 a₁ a₁ hp.1.2 hp.1.2 hp'.1 hp'.2 hq'.1 hq'.2
      have e' := tr _ (𝟙 X) x y₁ y₁ y₂ y₂ q.1 q.2 q.1 q.2 a₁ a₁ hp.1.2 hp.1.2 hq'.1 hq'.2 hq'.1 hq'.2
      rw [v _ (𝟙 X) x p hp, v _ (𝟙 X) x q hq, e, ← e']) (fun c Z r z hz => by
      choose J hJ using fun χ : Z ⟶ X => exists_chart hL (χ z)
      have e : (r ≫ t c) ≫ ν = (r ≫ ν) ≫ t (σ c) := by rw [Category.assoc, Category.assoc, hσ]
      have hz' : (r ≫ t c) z ∈ π ⁻¹ᵁ V := by
        change π (t c (r z)) ∈ V
        rw [hπ₂]
        exact hz
      have m₁ : r z ∈ O (J r, J (r ≫ ν)) := ⟨hz, mem_twist.2 ⟨hJ r, hJ (r ≫ ν)⟩⟩
      have m₂ : (r ≫ t c) z ∈ O (J (r ≫ t c), J ((r ≫ t c) ≫ ν)) :=
        ⟨hz', mem_twist.2 ⟨hJ (r ≫ t c), hJ ((r ≫ t c) ≫ ν)⟩⟩
      refine ⟨_, _, m₁, m₂, ?_⟩
      have key := huj c Z r z J hJ
      rw [val_eq_uv, val_eq_uv, val_eq_uv, val_eq_uv] at key
      rw [v Z r z _ m₁, v Z _ z _ m₂]
      dsimp only
      rw [hc c Z r z y₂ (J r) _ hz.2 (hJ r) (hJ _)]
      rw [e] at key ⊢
      rw [hc (σ c) Z (r ≫ ν) z y₁ (J (r ≫ ν)) _ (mem_pull.1 (l₁ _ m₁).1) (hJ _) (hJ _),
        ← mul_inv_eq_iff_eq_mul.2 key]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel)
    refine ⟨g, fun Z r z i k a₁ a₂ hi hk => ?_⟩
    have m : r z ∈ O (i, k) := ⟨⟨mem_pull.2 a₁, a₂⟩, mem_twist.2 ⟨hi, hk⟩⟩
    exact (hg Z r z _ m).trans (v Z r z _ m)
  choose g hg using H
  refine ⟨⟨fun p => g (p.1 PUnit.unit) p.2⟩, isGen_of_flat (π := π) _
    fun x y₁ y₁' y₂ y₂' a a' b b' => ?_⟩
  obtain ⟨i, hi⟩ := exists_chart hL x
  obtain ⟨k, hk⟩ := exists_chart hL (ν x)
  exact (hg y₁ y₂ _ (𝟙 X) x i k a b hi hk).trans
    ((tr _ (𝟙 X) x y₁ y₁' y₂ y₂' i k i k a a' b b' hi hk hi hk).trans
      (congrArg _ (hg y₁' y₂' _ (𝟙 X) x i k a' b' hi hk).symm))
end GlobalTheory.LinDescent
