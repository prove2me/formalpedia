-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExpLift.exists_local_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:26:37.393987+00:00
-- url     : https://prove2.me/submissions/aebe6385-8eda-49f5-bef4-d4a9ce3436e4

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_2c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLinearLiftOfAdditiveFamily
import Theorems.hex_4d.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLift_ex_zero
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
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
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpLift
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] {g n : ℕ}
  {M : LieModel G (𝟙 (Sp R)) (Fin g → R)} {B : Set (Fin n → ℂ)} {ψ : (Fin n → ℂ) → (R →+* ℂ)}
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExpLift
theorem _root_.solution (e : FamExp G M B ψ) {m : ℕ} {B' : Set (Fin n → ℂ)}
    (u : ∀ b : Fin n → ℂ, (Fin m → ℂ) → (Over.mk (spMap (ψ b)) ⟶ G)) (hsub : B' ⊆ B)
    (hu : ∀ b ∈ B', ∀ z w, u b (z + w) = u b z * u b w)
    (hhol : IsHolTo (B' ×ˢ Set.univ) (fun bz : (Fin n → ℂ) × (Fin m → ℂ) => (u bz.1 bz.2).left))
    {b₀ : Fin n → ℂ} (hb₀ : b₀ ∈ B') :
    ∃ k : (Fin n → ℂ) × (Fin m → ℂ) → (Fin g → ℂ), k (b₀, 0) = 0 ∧
      ∀ᶠ bz in 𝓝 (b₀, (0 : Fin m → ℂ)), DifferentiableAt ℂ k bz ∧ u bz.1 bz.2 = e.ex bz.1 (k bz) ∧ bz.1 ∈ B' := by
  obtain ⟨V, N, f, L, hV, hLan, hL3, hL4⟩ := e.log b₀ (hsub hb₀)
  have hu0 : u b₀ 0 = 1 := by
    have h0 := hu b₀ hb₀ 0 0
    rw [add_zero] at h0
    exact mul_left_cancel (h0.symm.trans (_root_.mul_one _).symm)
  have hue : u b₀ 0 = e.ex b₀ 0 := by rw [hu0, ex_zero e (hsub hb₀)]
  have hV' : ⊤ ≤ (u b₀ 0).left ⁻¹ᵁ V := by rw [hue]; exact hV
  let Φ : (Fin n → ℂ) × (Fin m → ℂ) → (Fin n → ℂ) × (Fin N → ℂ) :=
    fun bz => (bz.1, fun j => valAt' (u bz.1 bz.2).left V (f j))
  have hΦd : ∀ bz : (Fin n → ℂ) × (Fin m → ℂ), bz ∈ B' ×ˢ Set.univ ∧ ⊤ ≤ (u bz.1 bz.2).left ⁻¹ᵁ V →
      DifferentiableAt ℂ Φ bz := by
    intro bz hbz
    refine differentiableAt_fst.prodMk (differentiableAt_pi.mpr fun j => ?_)
    exact ((hhol V (f j)).2 bz hbz).differentiableAt ((hhol V (f j)).1.mem_nhds hbz)
  have hmem : (b₀, (0 : Fin m → ℂ)) ∈ B' ×ˢ Set.univ ∧ ⊤ ≤ (u b₀ 0).left ⁻¹ᵁ V :=
    ⟨⟨hb₀, Set.mem_univ _⟩, hV'⟩
  have hSn : ∀ᶠ bz in 𝓝 (b₀, (0 : Fin m → ℂ)), bz ∈ B' ×ˢ Set.univ ∧ ⊤ ≤ (u bz.1 bz.2).left ⁻¹ᵁ V :=
    (hhol V 0).1.mem_nhds hmem
  have hΦt : Tendsto Φ (𝓝 (b₀, 0)) (𝓝 (Φ (b₀, 0))) := (hΦd _ hmem).continuousAt
  have hΦ0 : Φ (b₀, 0) = (b₀, fun j => valAt' (e.ex b₀ 0).left V (f j)) := by
    show (b₀, fun j => valAt' (u b₀ 0).left V (f j)) = _
    rw [hue]
  have hLd : ∀ᶠ p in 𝓝 (Φ (b₀, 0)), DifferentiableAt ℂ L p := by
    rw [hΦ0]
    exact hLan.eventually_analyticAt.mono fun p hp => hp.differentiableAt
  rw [← hΦ0] at hL4
  refine ⟨fun bz => L (Φ bz), ?_, ?_⟩
  · show L (Φ (b₀, 0)) = 0
    rw [hΦ0]
    exact hL3.self_of_nhds
  · filter_upwards [hSn, hΦt.eventually hL4, hΦt.eventually hLd] with bz hbz h4 hd
    exact ⟨hd.comp bz (hΦd bz hbz), h4 (u bz.1 bz.2) hbz.2 (fun j => rfl), hbz.1.1⟩
end GlobalTheory.CompanionTheory.Ar.Flat.ExpLift
