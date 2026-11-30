-- Prove2me | Theorems.hex_0e.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Roots_point_gen
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FMX.Roots.point_gen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:01:38.084132+00:00
-- url     : https://prove2.me/theorems/0ee2dc5c-d2f3-5960-b560-fb610eb04f69
-- title:
--   Roots: point gen
-- statement:
--   The Roots construction uses the point gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameHeightFormula.lean#L89-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameHeightFormula.lean#L89-L206

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle
import Definitions.hex_ee.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorRatioRegularOfInverseStatement
import Definitions.hex_d7.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProdIicBlockDiagDetFactorsStatement
import Definitions.hex_19.hex_68.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EqNegSumIicDifferencesStatement
import Definitions.hex_ad.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RatioSuccessiveNonzeroRegularStatement
import Definitions.hex_97.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ModelMonomialWeightProductStatement
import Definitions.hex_9e.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameTwistCompatStatement
import Definitions.hex_3c.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameTwistDegreeStatement
import Definitions.hex_44.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameHeightFormula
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.Roots

theorem GlobalTheory.CompanionTheory.Ar.PB.FMX.Roots.point_gen {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
    {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ}
    {Ω : Type} [Field Ω] [CharZero Ω] {K₀ : Type} [Fintype K₀] {J₀ : K₀ → Type} [∀ k, Fintype (J₀ k)]
    {x₀ : (Σ k, J₀ k) → Ω} {𝔐 : HodgeCpt Y S x₀} {bW : WBases 𝔐} {bO : OmBases 𝔐}
    {n m : CMType H ⊕ CMType H → ℕ} {φ : ∀ s, Fin (n s) → Module.Dual Ω (EE 𝔐)}
    (hF : FormsOK 𝔐 bW bO m φ) (h : ModelOK (aOf 𝔐 bW bO φ) x₀ m)
    {𝔐' : HodgeCpt Y S (yv (p := D.p) (q := D.q) (aOf 𝔐 bW bO φ) x₀)} {pr : 𝔐'.X ⟶ 𝔐.X} {j : 𝔐.Li →+ 𝔐'.Li}
    {Fl : 𝔐'.Flag} (hO : HodgeOver 𝔐' 𝔐 pr (algebraMap Ω (GenField Ω (rk (CMType H) D.p D.q))) j)
    (hV : ∀ s, 𝔐'.V s = (𝔐.V s).pull 𝔐'.ξ pr j) (hC : ColFlags 𝔐 bW bO j Fl)
    (τ : CMType H) (i : Fin (D.p + D.q)) (p' : Cpt 𝔐'.ξ) (cc : ∀ k, idx (p := D.p) (q := D.q) J₀ n k)
    (hc : InChart 𝔐'.ξ (seg (yv (p := D.p) (q := D.q) (aOf 𝔐 bW bO φ) x₀)) cc p') :
    Fl.rootLat (τ, i) p' = Submodule.span (regAt 𝔐'.ξ p')
      {(∏ k, yv (p := D.p) (q := D.q) (aOf 𝔐 bW bO φ) x₀ ⟨k, cc k⟩ ^
        (if h0 : (i : ℕ) = 0 then -(model (aOf 𝔐 bW bO φ) x₀ m h).dy (τ, i)
          else (model (aOf 𝔐 bW bO φ) x₀ m h).dy (τ, ⟨(i : ℕ) - 1, by have := i.2; omega⟩) -
            (model (aOf 𝔐 bW bO φ) x₀ m h).dy (τ, i)) k)} := by sorry
