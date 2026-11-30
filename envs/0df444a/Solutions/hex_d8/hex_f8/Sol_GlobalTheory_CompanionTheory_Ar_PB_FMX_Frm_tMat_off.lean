-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm.tMat_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:57:52.397002+00:00
-- url     : https://prove2.me/submissions/fca60318-3ff8-48fa-8794-8368afe9e6e0

import Mathlib
import Definitions.hex_8d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetMemSubring
import Definitions.hex_b7.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorExpansionOfScaledProduct
import Theorems.hex_98.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Frm_pos_cover
import Theorems.hex_33.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Frm_blocks_wEmb_omEmb
import Theorems.hex_7b.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Frm_blocks_omEmb_wEmb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
variable {Ψ : Type} {p q : ℕ} {Ω : Type} [Field Ω] {n : Ψ ⊕ Ψ → ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
theorem _root_.solution (Ts : ∀ s, Matrix (Fin (rk Ψ p q s)) (Fin (rk Ψ p q s)) Ω) (τ : Ψ) (s : Ψ ⊕ Ψ)
    (hs : s = .inl τ ∨ s = .inr τ) (l : Fin (rk Ψ p q s)) (b : Fin (p + q))
    (hb : ¬ ∃ l', posOf p q s l' = b) : tMat Ts τ (posOf p q s l) b = 0 := by
  rcases hs with rfl | rfl
  · rcases pos_cover b with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact blocks_wEmb_omEmb _ _ l a
    · exact absurd ⟨a, rfl⟩ hb
  · rcases pos_cover b with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact absurd ⟨a, rfl⟩ hb
    · exact blocks_omEmb_wEmb _ _ l a
end GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
