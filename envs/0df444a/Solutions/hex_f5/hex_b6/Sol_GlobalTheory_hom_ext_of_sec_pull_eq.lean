-- Prove2me | solution 1 for GlobalTheory.hom_ext_of_sec_pull_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:58:21.945397+00:00
-- url     : https://prove2.me/submissions/36d06dd7-9fb2-44bd-abd9-90baa78bf7bf

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomExtOfSecPullEq
import Theorems.hex_00.hex_c8.Thm_P2M_GlobalTheory___comp_eq_of_gs_eq_33c77841e604
import Theorems.hex_b4.hex_e1.Thm_GlobalTheory_exists_sec_extend_pos
import Theorems.hex_76.hex_ba.Thm_GlobalTheory_gs_pull_extend
import Theorems.hex_72.hex_9c.Thm_GlobalTheory_mem_wchart_oneTerm
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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


section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm
private theorem gs_eq_stalkMap_gs_id_uniformization {X Z : Scheme.{0}} (r : Z ⟶ X) (z : Z) (U : X.Opens) (hz : r z ∈ U) (b : Γ(X, U)) :
    gs r z U b = (r.stalkMap z).hom (gs (𝟙 X) (r z) U b) := by
  rw [gs_eq r z U hz, gs_eq (𝟙 X) (r z) U hz]
  have e := congrArg (fun φ => φ.hom b) (r.germ_stalkMap U z hz)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e
  exact e.symm
private theorem isUnit_gs_of_mem_basicOpen' {X Z : Scheme.{0}} (r : Z ⟶ X) (z : Z) {U : X.Opens} (b : Γ(X, U))
    (hb : r z ∈ X.basicOpen b) : IsUnit (gs r z U b) := by
  have hU : r z ∈ U := X.basicOpen_le b hb
  rw [gs_eq_stalkMap_gs_id_uniformization r z U hU, gs_eq (𝟙 X) (r z) U hU]
  exact ((X.mem_basicOpen b (r z) hU).1 hb).map (r.stalkMap z).hom
private theorem mem_basicOpen_of_isUnit_gs {X Z : Scheme.{0}} (r : Z ⟶ X) (z : Z) {U : X.Opens} (b : Γ(X, U))
    (hU : r z ∈ U) (hb : IsUnit (gs r z U b)) : r z ∈ X.basicOpen b := by
  rw [gs_eq_stalkMap_gs_id_uniformization r z U hU, gs_eq (𝟙 X) (r z) U hU] at hb
  rw [X.mem_basicOpen b (r z) hU]
  exact (isUnit_map_iff (r.stalkMap z).hom _).1 hb
private theorem exists_mem_basicOpen_of_mem_nonzeroLocus {X : Scheme.{0}} {L : LB X} {n : ℕ} (a : H0 L n) {x : X}
    (hx : x ∈ nonzeroLocus a) : ∃ j : L.ι, x ∈ X.basicOpen (a.f fun _ => j) := by
  unfold nonzeroLocus at hx
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  obtain ⟨j, rfl⟩ : ∃ j, k = fun _ => j := ⟨k 0, funext fun q => congrArg k (Subsingleton.elim q 0)⟩
  exact ⟨j, hk⟩
private theorem mem_nonzeroLocus_of_mem_basicOpen {X : Scheme.{0}} {L : LB X} {n : ℕ} (a : H0 L n) (j : L.ι) {x : X}
    (hx : x ∈ X.basicOpen (a.f fun _ => j)) : x ∈ nonzeroLocus a := by
  unfold nonzeroLocus
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨fun _ => j, hx⟩
private theorem exists_mem_chart' {X : Scheme.{0}} {L : LB X} (hL : L.IsLB) (x : X) : ∃ j, x ∈ L.U j := by
  have hx : x ∈ ⨆ i, L.U i := by
    rw [hL.cover]
    trivial
  exact TopologicalSpace.Opens.mem_iSup.1 hx
end GlobalTheory
end
end

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm
namespace GlobalTheory
theorem _root_.solution : ∀ (X Z : Scheme.{0}) [CompactSpace X] [QuasiSeparatedSpace X] (L : LB X), L.IsLB → (∃ (N : ℕ) (_ : 1 ≤ N) (κ : Type) (s : κ → H0 L N), (⨆ i, nonzeroLocus (s i) = ⊤) ∧ ∀ i, IsAffineOpen (nonzeroLocus (s i))) → ∀ (f g : Z ⟶ X) (v : LB.Iso (L.pull f) (L.pull g)), v.IsGen → (∀ (n : ℕ), 1 ≤ n → ∀ (a : H0 L n) (z : Z) (j j' : L.ι), g z ∈ L.U j → f z ∈ L.U j' → Geo.Tor.gs g z _ (a.f (fun _ => j)) = (Geo.Tor.gw v (𝟙 Z) z j (fun _ => j') ^ n).val * Geo.Tor.gs f z _ (a.f (fun _ => j'))) → f = g := by
  intro X Z _ _ L hL hcov f g v _ hrel
  obtain ⟨N, hN, κ, s, hD, haff⟩ := hcov
  have fg : ∀ (n : ℕ), 1 ≤ n → ∀ (a : H0 L n) (z : Z), f z ∈ nonzeroLocus a → g z ∈ nonzeroLocus a := by
    intro n hn a z hz
    obtain ⟨j', hj'⟩ := exists_mem_basicOpen_of_mem_nonzeroLocus a hz
    obtain ⟨j, hj⟩ := exists_mem_chart' hL (g z)
    have hf' : f z ∈ L.U j' := (mem_wchart_oneTerm (0 : Fin 1)).1 (X.basicOpen_le _ hj')
    have hgw : g z ∈ (L.LinComb (fun _ : Fin 1 => 𝟙 X) fun _ => (n : ℤ)).U (fun _ => j) :=
      (mem_wchart_oneTerm (0 : Fin 1)).2 hj
    have u2 : IsUnit (gs g z _ (a.f fun _ => j)) := by
      rw [hrel n hn a z j j' hj hf']
      exact (Units.isUnit _).mul (isUnit_gs_of_mem_basicOpen' f z _ hj')
    exact mem_nonzeroLocus_of_mem_basicOpen a j (mem_basicOpen_of_isUnit_gs g z _ hgw u2)
  have hW : ⨆ i, f ⁻¹ᵁ nonzeroLocus (s i) = ⊤ := by
    refine eq_top_iff.2 fun z _ => TopologicalSpace.Opens.mem_iSup.2 ?_
    have hz : f z ∈ ⨆ i, nonzeroLocus (s i) := by
      rw [hD]
      trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hz
    exact ⟨i, hi⟩
  refine (Z.openCoverOfIsOpenCover (fun i => f ⁻¹ᵁ nonzeroLocus (s i)) hW).hom_ext f g fun i => ?_
  show (f ⁻¹ᵁ nonzeroLocus (s i)).ι ≫ f = (f ⁻¹ᵁ nonzeroLocus (s i)).ι ≫ g
  refine ι_comp_eq_of_gs_eq f g (haff i) _ le_rfl (fun z hz => fg N hN (s i) z hz) fun a z hz => ?_
  have hfD : f z ∈ nonzeroLocus (s i) := hz
  have hgD : g z ∈ nonzeroLocus (s i) := fg N hN (s i) z hz
  obtain ⟨j, hb⟩ := exists_mem_basicOpen_of_mem_nonzeroLocus (s i) hgD
  have hgj : g z ∈ L.U j := (mem_wchart_oneTerm (0 : Fin 1)).1 (X.basicOpen_le _ hb)
  obtain ⟨j', hfj'⟩ := exists_mem_chart' hL (f z)
  obtain ⟨m, t, hm, ht⟩ := exists_sec_extend_pos hL (s i) a
  have step_before_last_eq_s_succ := hrel N hN (s i) z j j' hgj hfj'
  have eq_t := hrel (N * m) (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))) t z j j' hgj hfj'
  have ext_g := gs_pull_extend (s i) t a ht g z j hgD hgj
  have ext_f := gs_pull_extend (s i) t a ht f z j' hfD hfj'
  have hu : IsUnit (gs g z _ ((s i).f fun _ => j)) := isUnit_gs_of_mem_basicOpen' g z _ hb
  have key : gs g z _ ((s i).f fun _ => j) ^ m * gs g z _ a =
      gs g z _ ((s i).f fun _ => j) ^ m * gs f z _ a := by
    rw [← ext_g, eq_t, ext_f, step_before_last_eq_s_succ, mul_pow, ← Units.val_pow_eq_pow_val, ← pow_mul]
    ring
  exact ((hu.pow m).mul_left_cancel key).symm
end GlobalTheory
