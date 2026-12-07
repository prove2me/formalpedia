-- Prove2me | Theorems.hex_00.hex_a6.Thm_PositivityTheory_Rg_BcB_F_FinConv_conv_eq
-- name    : PositivityTheory.Rg.BcB.F.FinConv.conv_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:30:55.754589+00:00
-- url     : https://prove2.me/theorems/00a62945-dce6-5701-b11d-4d925c9a6dc7
-- title:
--   Fin Conv: conv eq
-- statement:
--   The Fin Conv construction uses the conv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/PFinConv.lean#L317-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/PFinConv.lean#L317-L380

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_61.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralPointsOpenCompactStatement
import Definitions.hex_10.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyNrmLTwConj
import Definitions.hex_fa.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PFinConv
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_9f.hex_3e.Thm_GlobalTheory_SplitCentral_hmul
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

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
open PositivityTheory.Rg.BcB.F.FinConv
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem PositivityTheory.Rg.BcB.F.FinConv.conv_eq (h1 : IntHint) (h2 : HintProd) (B : Block E) {S : Set (Pl E)}
    (hmul : ∀ (i : Slot S) (x y : Gf E B.a B.b), i.cp B.a B.b (x * y) = i.cp B.a B.b x * i.cp B.a B.b y)
    (hcont : ∀ i : Slot S, Continuous (i.cp B.a B.b))
    (hinj : ∀ x y : Gf E B.a B.b, (∀ i : Slot S, i.cp B.a B.b x = i.cp B.a B.b y) → x = y)
    (hsurj : ∀ y : ∀ i : Slot S, GLw B.a i.pl × GLw B.b i.pl, (∀ᶠ i in cofinite, y i ∈ K2 B.a B.b i.pl) →
      ∃ x, ∀ i : Slot S, i.cp B.a B.b x = y i)
    (hev : ∀ x : Gf E B.a B.b, ∀ᶠ i : Slot S in cofinite, i.cp B.a B.b x ∈ K2 B.a B.b i.pl)
    (hK : ∀ x, x ∈ (Kf E B.a).prod (Kf E B.b) ↔ ∀ i : Slot S, i.cp B.a B.b x ∈ K2 B.a B.b i.pl)
    (hcpt : ∀ C : ∀ i : Slot S, Set (GLw B.a i.pl × GLw B.b i.pl), (∀ i, IsCompact (C i)) →
      (∀ᶠ i in cofinite, C i = K2 B.a B.b i.pl) → IsCompact {x : Gf E B.a B.b | ∀ i : Slot S, i.cp B.a B.b x ∈ C i})
    {φ₁ φ₂ φ₁' φ₂' : ∀ w : Pl E, LF B.a B.b w} (h₁ : IsTestP φ₁) (h₂ : IsTestP φ₂) (h₁' : IsTestP φ₁')
    (h₂' : IsTestP φ₂') (g : Hf E B.a B.b) :
    ∫ h, finFn S φ₁ φ₂ h * finFn S φ₁' φ₂' (h⁻¹ * g) ∂B.ν =
      B.vol * finFn S (fun w => mconv (φ₁ w) (φ₁' w)) (fun w => mconv (φ₂ w) (φ₂' w)) g := by sorry
