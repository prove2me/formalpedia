-- Prove2me | solution 1 for GlobalTheory.Poinc.OrbTrace.comp_mem_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:29:57.121662+00:00
-- url     : https://prove2.me/submissions/39d2069b-469e-472b-a3ee-c2850aee8b46

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_0f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedLatticeQuadraticSumGeDiagonal
import Definitions.hex_d8.hex_89.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_FinitePosDefFormSublevel
import Definitions.hex_0c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproxOrbitSumsOfGaloisClassSums
import Theorems.hex_bd.hex_c0.Thm_GlobalTheory_Poinc_OrbTrace_cm_trans
import Theorems.hex_d4.hex_70.Thm_GlobalTheory_Poinc_OrbTrace_cm_map
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_ef.hex_10.Thm_GlobalTheory_PerfectPairing_Val_mul_right
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.OrbTrace
variable {X X' : Type} [AddCommGroup X] [AddCommGroup X'] {N : ℕ}
variable {O : Type} [CommRing O] [Module O X] [Module O X'] {N₁ : ℕ}
namespace GlobalTheory.Poinc.OrbTrace
theorem _root_.solution [Module.Free ℤ X] [Module.Finite ℤ X] {ι : Type} {a c : ι → X} (γ : X →ₗ[ℤ] X)
    (h1 : ∀ (c : O) x, CongMod N (γ (c • x)) (c • γ x)) (h2 : (N : ℤ) ∣ LinearMap.det γ - 1) (h3 : ∀ x, CongMod N₁ (γ x) x)
    (hc : c ∈ orbit O N₁ N LinearMap.id a) : (fun i => γ (c i)) ∈ orbit O N₁ N LinearMap.id a := by
  obtain ⟨δ, g1, g2, g3, g4⟩ := hc
  refine ⟨γ ∘ₗ δ, fun o x => cm_trans (cm_map γ (g1 o x)) (h1 o _), ?_, fun x => cm_trans (h3 _) (g3 x),
    fun i => cm_map γ (g4 i)⟩
  rw [LinearMap.det_comp]
  have : LinearMap.det γ * LinearMap.det δ - 1 = (LinearMap.det γ - 1) * LinearMap.det δ + (LinearMap.det δ - 1) := by ring
  rw [this]
  exact dvd_add (h2.mul_right _) g2
end GlobalTheory.Poinc.OrbTrace
