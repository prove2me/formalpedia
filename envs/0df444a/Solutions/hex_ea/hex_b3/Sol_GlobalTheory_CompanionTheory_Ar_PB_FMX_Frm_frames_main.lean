-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm.frames_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T01:15:44.671617+00:00
-- url     : https://prove2.me/submissions/be4b6bf8-7bce-458a-9c34-1c92cfbf9b92

import Mathlib
import Definitions.hex_8d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetMemSubring
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Definitions.hex_16.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsComponentInChartRegularStatement
import Definitions.hex_bd.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalFrameOfTwistGenerationStatement
import Definitions.hex_46.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorRatioRegularOfMatrixIdentityStatement
import Definitions.hex_c5.hex_46.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorExpansionOfScaledProductStatement
import Definitions.hex_22.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CauchyBinetSumPositionedMinorsStatement
import Definitions.hex_8b.hex_09.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TMatBlockDiagDetFactorsStatement
import Definitions.hex_98.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProdXbPowEqXcOfPowStatement
import Definitions.hex_87.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameChangeRegular
import Theorems.hex_78.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Frm_frames_pure
import Theorems.hex_35.hex_1f.Thm_GlobalTheory_T_exists_component_in_chart_regular
import Theorems.hex_cd.hex_68.Thm_GlobalTheory_T_local_frame_of_twist_generation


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
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (S : Finset ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (K₀ : Type) [Fintype K₀] (J₀ : K₀ → Type) [∀ k, Fintype (J₀ k)] (x₀ : (Σ k, J₀ k) → Ω) (𝔐 : HodgeCpt Y S x₀) (bW : WBases 𝔐) (bO : OmBases 𝔐) (n m : CMType H ⊕ CMType H → ℕ) (φ : ∀ s, Fin (n s) → Module.Dual Ω (EE 𝔐)), FormsOK 𝔐 bW bO m φ → CoordTie ℤ 𝔐.ξ (seg (xb (p := D.p) (q := D.q) (aOf 𝔐 bW bO φ) x₀)) → FramesOK (aOf 𝔐 bW bO φ) x₀ m := by
  intro E _ _ _ H D l Xo c Y S Ω _ _ K₀ _ J₀ _ x₀ 𝔐 bW bO n m φ hF tie Q hQ hrel hle
  classical
  choose cb hcb using hrel
  obtain ⟨P, hP, hreg⟩ := GlobalTheory.T.exists_component_in_chart_regular _ tie Q hQ hle cb hcb
  have hc0 := TiePrimes.ne_of_seg hP.1
  have hrat : ∀ k i, xb (aOf 𝔐 bW bO φ) x₀ ⟨k, i⟩ / xb (aOf 𝔐 bW bO φ) x₀ ⟨k, cb k⟩ ∈ regAt 𝔐.ξ P :=
    fun k i => TiePrimes.ratio_mem hP ⟨k, i⟩
  have hin : InChart 𝔐.ξ (seg x₀) (fun k => cb (baseInl k)) P := by
    refine ⟨Finset.prod_ne_zero_iff.2 fun k _ => hc0 (baseInl k), fun c' => ?_⟩
    rw [← Finset.prod_div_distrib]
    exact prod_mem fun k _ => hrat (baseInl k) (c' k)
  choose Ts C B hT hAT hBC hC hB using fun s =>
    GlobalTheory.T.local_frame_of_twist_generation 𝔐.ξ (seg x₀) (LL 𝔐 s) (m s) (n s) (rk (CMType H) D.p D.q s) (VV 𝔐 s) (φ s) (cc 𝔐 bW bO s)
      (hF.1 s) (hF.2.1 s).1 (hF.2.1 s).2 (hF.2.2.1 s) P _ hin
  obtain ⟨F, rfl, h1, h2, h3⟩ := frames_pure (aOf 𝔐 bW bO φ) x₀ m (regAt 𝔐.ξ P) cb hc0 hrat Ts C B hT hAT hBC hC hB
  exact ⟨F, h1, hcb, fun r I => ⟨hreg _ (h2 r I).1, hreg _ (h2 r I).2⟩,
    fun r hr => ⟨(h3 r hr).1, hreg _ (h3 r hr).2.1, hreg _ (h3 r hr).2.2⟩⟩
end GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
