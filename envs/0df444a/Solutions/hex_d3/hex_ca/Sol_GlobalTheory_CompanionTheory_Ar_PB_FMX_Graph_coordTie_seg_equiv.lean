-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.Graph.coordTie_seg_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:54:27.401052+00:00
-- url     : https://prove2.me/submissions/9f401e0e-5e53-481c-8ad9-66d92fc15073

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_83.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameCoeffsRegularInChart
import Definitions.hex_d5.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsJoinBlocksStatement
import Definitions.hex_e6.hex_75.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DetT
import Definitions.hex_9e.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameChangeDeterminant
import Theorems.hex_4b.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_AddBlockMulti_coordTie_comp_equiv
import Theorems.hex_7d.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_coordTie_comp_equiv
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_65.hex_14.Thm_GlobalTheory_T_coords_join_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.Graph
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.Graph
theorem _root_.solution {K₀ K' K : Type} [Fintype K₀] [Fintype K'] [Fintype K] {J₀ : K₀ → Type} {J' : K' → Type}
    {J : K → Type} [∀ k, Fintype (J₀ k)] [∀ k, Fintype (J' k)] (e : K₀ ⊕ K' ≃ K)
    (F : ∀ a, Sum.elim J₀ J' a ≃ J (e a)) (x₀ : (Σ k, J₀ k) → Ω) (w : (Σ k, J' k) → Ω) (y : (Σ k, J k) → Ω)
    (h₁ : ∀ k i, y ⟨e (.inl k), F (.inl k) i⟩ = x₀ ⟨k, i⟩)
    (h₂ : ∀ k i, y ⟨e (.inr k), F (.inr k) i⟩ = w ⟨k, i⟩)
    (h : CoordTie ℤ ξ (seg x₀)) (hw : ∀ (k : K') (p : Cpt ξ), ∃ i, InChart ξ (fun i' : J' k => w ⟨k, i'⟩) i p) :
    CoordTie ℤ ξ (seg y) := by
  have h2 := GlobalTheory.T.coords_join_blocks X Ω ξ K₀ J₀ x₀ K' J' w h hw
  have h3 := GlobalTheory.CompanionTheory.Ar.FlagBun.coordTie_comp_equiv h2 (Equiv.piCongr e F).symm
  convert h3 using 1
  funext c'
  obtain ⟨c, rfl⟩ := (Equiv.piCongr e F).surjective c'
  simp only [Function.comp, Equiv.symm_apply_apply]
  show ∏ k, y ⟨k, Equiv.piCongr e F c k⟩ = _
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
  simp only [Equiv.piCongr_apply_apply, h₁, h₂]
end GlobalTheory.CompanionTheory.Ar.PB.FMX.Graph
