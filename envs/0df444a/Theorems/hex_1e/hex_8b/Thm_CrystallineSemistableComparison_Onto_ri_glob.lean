-- Prove2me | Theorems.hex_1e.hex_8b.Thm_CrystallineSemistableComparison_Onto_ri_glob
-- name    : CrystallineSemistableComparison.Onto.ri_glob
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T11:18:06.619147+00:00
-- url     : https://prove2.me/theorems/1e8b2b2c-6ec5-540e-8cae-fa96ca4f3e30
-- title:
--   Onto: ri glob
-- statement:
--   The Onto construction uses the ri glob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/RelInjOf.lean#L48-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/RelInjOf.lean#L48-L131

import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_4d.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_OptUCoverPre
import Definitions.hex_ae.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_RelInjOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT

theorem CrystallineSemistableComparison.Onto.ri_glob (hSL : SiteLaws) (hMV : MVBij) (hCD : CovDesc) (hZR : ZarRel) (hTop : TopRes)
    {K : Type} [Field K] {W Z Y : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K)) (i : W ⟶ Z) [Mono i] (π : Y ⟶ Z)
    (ι : Type) [DecidableEq ι] (f : ι → Z.Opens) (hf : (⨆ o, f o) = ⊤)
    (hQ : Cosieve (On q i)) (hQ' : Cosieve (On (π ≫ q) (pullback.snd i π)))
    (hloc : ∀ (S : Finset ι), S.Nonempty → ∀ (a : ℕ) h h' (n : ℕ),
      Function.Bijective ((pullRC π rfl a (U := capU (fun o => inU q (f o)) S)
        (U' := capU (fun o => inU (π ≫ q) (π ⁻¹ᵁ f o)) S) hQ hQ' h h').mapH n))
    (a n : ℕ) (z : CH.Cn (G q a) n) (hz : CH.d (G q a) n z = 0) (hrel : z ∈ relS (G q a) (On q i) n)
    (hnull : RelNull (G (π ≫ q) a) (On (π ≫ q) (pullback.snd i π)) n (pullC π rfl a n z)) :
    RelNull (G q a) (On q i) n z := by sorry
