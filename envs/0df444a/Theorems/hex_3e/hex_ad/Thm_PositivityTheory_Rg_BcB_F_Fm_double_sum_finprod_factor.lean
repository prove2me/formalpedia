-- Prove2me | Theorems.hex_3e.hex_ad.Thm_PositivityTheory_Rg_BcB_F_Fm_double_sum_finprod_factor
-- name    : PositivityTheory.Rg.BcB.F.Fm.double_sum_finprod_factor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:26:38.62048+00:00
-- url     : https://prove2.me/theorems/3ead0925-3295-5718-8115-d924c02ceaf5
-- title:
--   Fm: double sum finprod factor
-- statement:
--   The Fm construction uses the double sum finprod factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/DoubleSumFinprodFactor.lean#L121-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/DoubleSumFinprodFactor.lean#L121-L135

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_47.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyMemKGL
import Definitions.hex_76.hex_98.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_DoubleSumFinprodFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
open PositivityTheory.Rg.BcB.F.Fm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem PositivityTheory.Rg.BcB.F.Fm.double_sum_finprod_factor {κ : Pl E → Type} [∀ w, Fintype (κ w)] (S : Set (Pl E)) (P : Finset (Pl E))
    (hPS : (↑P : Set (Pl E)) ⊆ S) (c : Pl E → ℂ) (hc : (S ∩ Function.mulSupport c).Finite)
    (f Nf : ∀ i : P, κ i → κ i → ℂ) (F : (∀ i : P, κ i) → (∀ i : P, κ i) → Pl E → ℂ)
    (hF : ∀ X Y, ∀ i ∉ P, F X Y i = c i) (hFP : ∀ X Y (i : P), F X Y i = f i (X i) (Y i))
    (G : Pl E → ℂ) (hG : ∀ i ∉ P, G i = c i) (hGP : ∀ i : P, G i = ∑ x, ∑ y, f i x y * Nf i x y) :
    ∑ X, ∑ Y, (∏ᶠ w ∈ S, F X Y w) * ∏ i : P, Nf i (X i) (Y i) = ∏ᶠ w ∈ S, G w := by sorry
