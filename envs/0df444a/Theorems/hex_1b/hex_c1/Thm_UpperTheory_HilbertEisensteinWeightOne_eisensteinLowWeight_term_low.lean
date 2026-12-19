-- Prove2me | Theorems.hex_1b.hex_c1.Thm_UpperTheory_HilbertEisensteinWeightOne_eisensteinLowWeight_term_low
-- name    : UpperTheory.HilbertEisensteinWeightOne.eisensteinLowWeight.term_low
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T17:34:49.589658+00:00
-- url     : https://prove2.me/theorems/1bc13861-1405-5303-8c46-14e2fc06cd8a
-- title:
--   eisenstein Low Weight: term low
-- statement:
--   The eisenstein Low Weight construction uses the term low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/EisensteinLowWeight.lean#L327-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/EisensteinLowWeight.lean#L327-L332

import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Definitions.hex_44.hex_16.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_CentralCharacterHolds
import Definitions.hex_49.hex_9f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_LibFresh
import Definitions.hex_37.hex_ed.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ChartEisIntDifferentiableAt
import Definitions.hex_b6.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_EisensteinLowWeight
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.eisensteinLowWeight
open Classical
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.HilbertEisensteinWeightOne.eisensteinLowWeight.term_low (c : HeightOneSpectrum (𝓞 F) → ℕ) (v : InfinitePlace F) (η : Fin 2 → Ad F) :
    DA (pI η 0 v) (pI η 1 v) * Rt c v η - Complex.I * (DB (pI η 0 v) (pI η 1 v) * Rt c v η) =
      DZ (pI η 0 v) (pI η 1 v) * Rt c v η +
        Phi c (η ᵥ* ((UpperTheory.V.TR.infGL F 2 (eps v) : GA F 2) : Matrix (Fin 2) (Fin 2) (Ad F))) := by sorry
