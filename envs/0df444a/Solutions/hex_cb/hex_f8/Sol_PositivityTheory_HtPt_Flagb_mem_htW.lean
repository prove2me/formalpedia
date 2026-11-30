-- Prove2me | solution 1 for PositivityTheory.HtPt.Flagb.mem_htW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:36:23.764317+00:00
-- url     : https://prove2.me/submissions/28ebb8d7-23cb-4cfb-983f-256f06cb0d84

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_87.hex_4e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbLoc
import Definitions.hex_f7.hex_b8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbGeo
import Definitions.hex_4e.hex_16.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ChartMonNeZero
import Theorems.hex_2e.hex_00.Thm_PositivityTheory_HtPt_Flagb_diff_facts
import Theorems.hex_c4.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_mem_eigSp_of_mem_htDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Flagb
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω} (𝔐 : HodgeCpt Y S y)
variable {𝔐}
variable {p : ℕ} {o : Type} [CommRing o] [Algebra o Ω]
namespace PositivityTheory.HtPt.Flagb
theorem _root_.solution {A : Subalgebra o Ω} {σ : E →+* Ω} {ds : A} (h : GeneratesDiff σ ds) {q : Cpt 𝔐.ξ}
    (hA : ∀ a ∈ A, a ∈ regAt 𝔐.ξ q) (σ₀ : 𝓞 E →+* Ω) (hσ : ∀ a : 𝓞 E, σ (a : E) = σ₀ a) (n : ℕ) (e : 𝔐.Li) :
    e ∈ 𝔐.M.htW 𝔐.t.PP.L n 𝔐.ρ σ₀ (differentIdeal ℤ (𝓞 E)) q ↔
      (ds : Ω) • e ∈ 𝔐.M.htDual 𝔐.t.PP.L n 𝔐.ρ σ₀ q := by
  obtain ⟨h1, h0, h2⟩ := diff_facts h
  constructor
  · intro he
    induction he using Submodule.span_induction with
    | mem x hx =>
      generalize (ds : Ω) = z at h2
      induction h2 using Submodule.span_induction with
      | mem u hu => obtain ⟨δ, hδ, rfl⟩ := hu; rw [hσ]; exact hx.2 δ hδ
      | zero => rw [zero_smul]; exact zero_mem _
      | add u v _ _ hu hv => rw [add_smul]; exact add_mem hu hv
      | smul a u _ hu =>
        have : (a • u) • x = (⟨a, hA _ a.2⟩ : regAt 𝔐.ξ q) • u • x := mul_smul (a : Ω) u x
        rw [this]; exact Submodule.smul_mem _ _ hu
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul a x _ hx =>
      have : (ds : Ω) • a • x = a • (ds : Ω) • x := smul_comm (ds : Ω) (a : Ω) x
      rw [this]; exact Submodule.smul_mem _ _ hx
  · intro he
    refine Submodule.subset_span ⟨?_, fun δ hδ => ?_⟩
    · have := (GlobalTheory.CompanionTheory.Ar.eigSp 𝔐.ρ σ₀).smul_mem (ds : Ω)⁻¹ (𝔐.M.mem_eigSp_of_mem_htDual _ _ _ _ he)
      rwa [smul_smul, inv_mul_cancel₀ h0, one_smul] at this
    · obtain ⟨a, ha⟩ := h1 δ hδ
      rw [← hσ, ha, mul_smul]
      exact Submodule.smul_mem _ (⟨a, hA _ a.2⟩ : regAt 𝔐.ξ q) he
end PositivityTheory.HtPt.Flagb
