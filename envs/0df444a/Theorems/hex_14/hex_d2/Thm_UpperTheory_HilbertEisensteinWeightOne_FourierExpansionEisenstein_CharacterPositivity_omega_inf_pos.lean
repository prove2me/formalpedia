-- Prove2me | Theorems.hex_14.hex_d2.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_CharacterPositivity_omega_inf_pos
-- name    : UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.CharacterPositivity.omega_inf_pos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T17:11:08.033147+00:00
-- url     : https://prove2.me/theorems/14d2a9b8-ebfb-5878-a9de-6a6863b79fbc
-- title:
--   Character Positivity: omega inf pos
-- statement:
--   The Character Positivity construction uses the omega inf pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/CharacterPositiveHolds.lean#L21-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/CharacterPositiveHolds.lean#L21-L41

import Definitions.hex_72.hex_75.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_HcToIdele
import Definitions.hex_44.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_CharacterPositiveHolds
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
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published GroundTheory.LocalField
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.CharacterPositivity
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.CharacterPositivity.omega_inf_pos (ω : HChar F) (h : IsOfFinOrder ω) (z : (InfiniteAdeleRing F)ˣ)
    (hz : ∀ w : InfinitePlace F, 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal
      (IsTotallyReal.isReal w) ((z : InfiniteAdeleRing F) w)) :
    ω.1 (ofInfinite z) = 1 := by sorry
