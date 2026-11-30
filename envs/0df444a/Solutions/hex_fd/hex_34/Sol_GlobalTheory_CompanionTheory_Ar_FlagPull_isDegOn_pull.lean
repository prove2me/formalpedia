-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagPull.isDegOn_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:48:12.399141+00:00
-- url     : https://prove2.me/submissions/1c0353b3-1c10-4d30-aa3a-4425af907ce5

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Theorems.hex_c4.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_tens_unit
import Theorems.hex_66.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_inChart_of_pull
import Theorems.hex_f2.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_exists_chart
import Theorems.hex_35.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_ratio_reg
import Theorems.hex_b3.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_monomial_pull
import Theorems.hex_8d.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_RegAtDom_regAt_dominates


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagPull
variable {K K' : Type} [Fintype K] [Fintype K'] {J : K → Type} {J' : K' → Type} [∀ k, Fintype (J k)]
  [∀ k, Fintype (J' k)] {κ : K → K'} {v : (Σ k, J k) → (Σ k, J' k)}
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] {i : Ω →+* Ω'} {y : (Σ k, J k) → Ω} {y' : (Σ k, J' k) → Ω'}
namespace GlobalTheory.CompanionTheory.Ar.FlagPull
theorem _root_.solution {X X' : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ξ' : Spec (CommRingCat.of Ω') ⟶ X'}
    {f : X' ⟶ X} (hd : Dominates ξ' ξ f i) (hg' : IsCptGen ξ')
    (hcov : ∀ p : Cpt ξ, ∃ c, InChart ξ (fun c' : ∀ k, J k => ∏ k, y ⟨k, c' k⟩) c p)
    (hv : AI.I1.IsBlockMap κ v) (hy : ∀ q, y' (v q) = i (y q)) {Λ : Lat ξ Ω} {Λ' : Lat ξ' Ω'}
    (hΛ : ∀ (p' : Cpt ξ') (hp : genPt ξ ⤳ f p'.1), ∃ t, Λ.IsGenAt ⟨f p'.1, hp⟩ t ∧ Λ'.IsGenAt p' (i t)) (n : ℤ)
    {a : K → ℤ} {e : Ω} (h : (Lat.tens (fun _ : Unit => Λ) fun _ => n).IsDegOn Set.univ y a e) :
    (Lat.tens (fun _ : Unit => Λ') fun _ => n).IsDegOn Set.univ y' (AI.I1.pullDeg κ a) (i e) := by
  refine ⟨(map_ne_zero i).2 h.1, fun p' _ c' hc' => ?_⟩
  obtain ⟨hp, hreg, -⟩ := RegAtDom.regAt_dominates X Ω ξ X' Ω' ξ' f i hd p'
  obtain ⟨t, ht, ht'⟩ := hΛ p' hp
  obtain ⟨d, hdv⟩ := exists_chart hv c'
  obtain ⟨hx0, hrat⟩ := ratio_reg hv hy hc' hdv
  have hch := inChart_of_pull hd hg' hcov p' hp hx0 hrat
  have h1 := h.2 ⟨f p'.1, hp⟩ trivial d hch
  rw [tens_unit ht] at h1
  rw [tens_unit ht', smul_eq_mul, monomial_pull hv hy a hdv, ← map_mul]
  obtain ⟨u, hu, hw⟩ := Flat.ZUnit.exists_of_span_eq (zpow_ne_zero n ht.1) h1
  simp only [smul_eq_mul] at h1 hw
  have hu' : (i u) ∈ regAt ξ' p' ∧ (i u)⁻¹ ∈ regAt ξ' p' :=
    ⟨hreg _ hu.2.1, by rw [← map_inv₀]; exact hreg _ hu.2.2⟩
  have hne : i u ≠ 0 := (map_ne_zero i).2 hu.1
  have e1 : (i t) ^ n = i u * i ((∏ k, y ⟨k, d k⟩ ^ a k) * e) := by
    rw [← map_zpow₀, hw, map_mul]
  rw [e1]
  refine le_antisymm ?_ ?_ <;> rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
  · exact ⟨⟨i u, hu'.1⟩, rfl⟩
  · refine ⟨⟨(i u)⁻¹, hu'.2⟩, ?_⟩
    show (i u)⁻¹ * (i u * _) = _
    rw [inv_mul_cancel_left₀ hne]
end GlobalTheory.CompanionTheory.Ar.FlagPull
