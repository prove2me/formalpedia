-- Prove2me | solution 2 for GlobalTheory.TwistChoice.exists_tied_choice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:42:46.296086+00:00
-- url     : https://prove2.me/submissions/77638ef2-ce75-4efb-95b7-47c5631b589a

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_15.hex_ce.Thm_GlobalTheory_TwistChoice_exists_tied_choice_of_reads

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
namespace GlobalTheory.TwistChoice
theorem _root_.solution (hc : ReadElsewhere D) {I : TwIn D} {t : TwPl D → TwPack D} {sd : D.what₂.places.Pl → Bool}
    (h : GoodData I t sd) (hr : ∀ w, RankTie (t w) (sd w.1) w.1)
    {ψ₀ : D.what₂.places.Pl → (G D.host.E D.nd.Om →* (D.what₂.LL)ˣ)} (hψ : IsCharOf t sd ψ₀) (hl : LocsCarry t sd ψ₀) :
    ∃ C : NChoice D, NChTie D C ∧ Records C t sd :=
  exists_tied_choice_of_reads hc (fun w => (h w).1) hr hψ hl
end GlobalTheory.TwistChoice
