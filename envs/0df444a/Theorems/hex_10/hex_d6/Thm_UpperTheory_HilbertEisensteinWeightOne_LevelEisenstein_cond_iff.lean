-- Prove2me | Theorems.hex_10.hex_d6.Thm_UpperTheory_HilbertEisensteinWeightOne_LevelEisenstein_cond_iff
-- name    : UpperTheory.HilbertEisensteinWeightOne.LevelEisenstein.cond_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T14:05:56.234492+00:00
-- url     : https://prove2.me/theorems/10d6c6b6-d599-552d-bc72-37b95bf73f69
-- title:
--   Level Eisenstein: cond iff
-- statement:
--   The Level Eisenstein construction uses the cond iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/SLevel.lean#L145-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/SLevel.lean#L145-L151

import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Definitions.hex_d7.hex_fd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SLevel
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_8b.hex_1a.Thm_Formalism_FourierDecayAlt_P_Wd1_cond_iff
import Theorems.hex_71.hex_ff.Thm_Formalism_FourierDecayAlt_P_Wd6_cond_iff
import Theorems.hex_e3.hex_8d.Thm_Formalism_FourierDecayAlt_P_Wd7_cond_iff
import Theorems.hex_68.hex_4e.Thm_Formalism_HermitianLattices_Ext_L3_NormOneGroup_cond_iff
import Theorems.hex_2d.hex_6a.Thm_Formalism_IndefR_Eqv_MF_cond_iff
import Theorems.hex_9d.hex_a6.Thm_Formalism_L2_SG_Pf_AtPt_cond_iff
import Theorems.hex_79.hex_7e.Thm_Formalism_L2_SG_Pf_RationalApproximateSolutions_cond_iff
import Theorems.hex_1a.hex_c8.Thm_PI_DensSplitW_cond_iff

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
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.LevelEisenstein
variable {F : Type} [Field F] [NumberField F]
variable [IsTotallyReal F]

theorem UpperTheory.HilbertEisensteinWeightOne.LevelEisenstein.cond_iff (c : HeightOneSpectrum (𝓞 F) → ℕ) {w : HeightOneSpectrum (𝓞 F)} {k : GL (Fin 2) (w.adicCompletion F)}
    (hk : k ∈ K1 w (c w)) (x : Fin 2 → Ad F) :
    cond c (x ᵥ* ((finGL F 2 (locGL F 2 w k) : GA F 2) : Matrix (Fin 2) (Fin 2) (Ad F))) ↔ cond c x := by sorry
