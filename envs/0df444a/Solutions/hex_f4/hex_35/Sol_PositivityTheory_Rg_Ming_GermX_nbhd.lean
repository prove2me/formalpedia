-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.GermX.nbhd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:38:05.839133+00:00
-- url     : https://prove2.me/submissions/b5e80f82-8a3f-4566-a197-4fa530e00531

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_fb.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_MeasurableSetBallM
import Theorems.hex_34.hex_4f.Thm_PositivityTheory_Rg_Ming_GermX_ballM_mono
import Theorems.hex_19.hex_5d.Thm_PositivityTheory_Rg_Ming_GermX_inv_close

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
open scoped Topology Pointwise
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.GermX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Rg.Ming.GermX
theorem _root_.solution (hb : BallSt) {N : ℕ} (S : Set (GL (Fin N) k)) (hS : S ∈ 𝓝 (1 : GL (Fin N) k)) :
    ∃ c : kˣ, valuation k (c : k) < 1 ∧ ∀ h ∈ KO k (Fin N),
      h.val ∈ ballM c (1 : Matrix (Fin N) (Fin N) k) → h ∈ S := by
  have hemb := Units.isEmbedding_embedProduct (M := Matrix (Fin N) (Fin N) k)
  rw [hemb.isInducing.nhds_eq_comap, Filter.mem_comap] at hS
  obtain ⟨t, ht, hts⟩ := hS
  rw [map_one] at ht
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 ht
  have hV' : MulOpposite.op ⁻¹' V ∈ 𝓝 (1 : Matrix (Fin N) (Fin N) k) :=
    MulOpposite.continuous_op.continuousAt hV
  obtain ⟨c₁, hc₁, hb₁⟩ := (hb k N N).2.1 1 U hU
  obtain ⟨c₂, hc₂, hb₂⟩ := (hb k N N).2.1 1 _ hV'
  have fin : ∀ c : kˣ, valuation k (c : k) < 1 → valuation k (c : k) ≤ valuation k (c₁ : k) →
      valuation k (c : k) ≤ valuation k (c₂ : k) → ∃ c : kˣ, valuation k (c : k) < 1 ∧ ∀ h ∈ KO k (Fin N),
      h.val ∈ ballM c (1 : Matrix (Fin N) (Fin N) k) → h ∈ S := by
    intro c hc h1 h2
    refine ⟨c, hc, fun h hh hx => hts ?_⟩
    show Units.embedProduct _ h ∈ t
    rw [Units.embedProduct_apply]
    exact hUV ⟨hb₁ (ballM_mono h1 hx), hb₂ (ballM_mono h2 (inv_close hh hx))⟩
  rcases le_total (valuation k (c₁ : k)) (valuation k (c₂ : k)) with h12 | h12
  · exact fin c₁ hc₁ le_rfl h12
  · exact fin c₂ hc₂ h12 le_rfl
end PositivityTheory.Rg.Ming.GermX
