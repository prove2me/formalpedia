-- Prove2me | solution 1 for GlobalTheory.TwistChoice.exists_tied_choice
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:04:43.291777+00:00
-- url     : https://prove2.me/submissions/d4776dd6-f2b6-4692-b597-667b71b56049

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_ef.hex_5d.Thm_GlobalTheory_TwistChoice_Reading_pulls_one
import Theorems.hex_4c.hex_b9.Thm_GlobalTheory_TwistChoice_ReadsAt_nonempty_reading
import Theorems.hex_5b.hex_00.Thm_GlobalTheory_TwistChoice_pack_choiceOf
import Theorems.hex_69.hex_ed.Thm_GlobalTheory_TwistChoice_psiAt_one
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
namespace GlobalTheory.TwistChoice
variable {D : D7}
theorem exists_tied_choice_of_reads (hc : ReadElsewhere D) {t : TwPl D → TwPack D} {sd : D.what₂.places.Pl → Bool}
    (h : ∀ w : TwPl D, ReadsAt (t w).1 (sd w.1) w.1) (hr : ∀ w, RankTie (t w) (sd w.1) w.1)
    {ψ₀ : D.what₂.places.Pl → (G D.host.E D.nd.Om →* (D.what₂.LL)ˣ)} (hψ : IsCharOf t sd ψ₀) (hl : LocsCarry t sd ψ₀) :
    ∃ C : NChoice D, NChTie D C ∧ Records C t sd := by
  have h1 : ∀ w, ∃ (p : TwPack D) (b : Bool), (ReadsAt p.1 b w ∧ ∀ hw : TwistedAt D w, p = t ⟨w, hw⟩ ∧ b = sd w) ∧
      HasReading p b w (ψ₀ w) := fun w => by
    by_cases hw : TwistedAt D w
    · exact ⟨t ⟨w, hw⟩, sd w, ⟨h ⟨w, hw⟩, fun _ => ⟨rfl, rfl⟩⟩, hψ.2.2 ⟨w, hw⟩⟩
    · obtain ⟨i, b, hi⟩ := hc w hw
      obtain ⟨ρ⟩ := hi.nonempty_reading 0
      rw [hψ.2.1 w hw]
      exact ⟨⟨i, ∅, 0, 1⟩, b, ⟨hi, fun h => absurd h hw⟩, ρ, ρ.pulls_one (psiAt_one b)⟩
  choose p b hp ρ hρ using h1
  have h2 : ∀ w, TwistedAt D w → RankTie (p w) (b w) w := fun w hw => by
    rw [((hp w).2 hw).1, ((hp w).2 hw).2]
    exact hr ⟨w, hw⟩
  refine ⟨choiceOfPack p b (fun w => (hp w).1) ρ h2, ⟨fun a => ?_, fun a => ?_, fun a => ?_,
      ⟨ψ₀, hψ.1, hρ, fun a => (hl a).2.2.2⟩, fun w x y z _ hx => (ρ w).emb_side x y z hx⟩,
    fun w => ⟨(pack_choiceOf _ _ _ _ _ _).trans ((hp w.1).2 w.2).1, ((hp w.1).2 w.2).2⟩⟩
  · exact (hl a).1.trans (congrArg Sigma.fst ((hp _).2 (D.nd.w_tw a)).1.symm)
  · exact (hl a).2.1.trans ((hp _).2 (D.nd.w_tw a)).2.symm
  · exact (hl a).2.2.1.trans (congrArg (fun q : TwPack D => q.2.1) ((hp _).2 (D.nd.w_tw a)).1.symm)
end GlobalTheory.TwistChoice
end
end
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
theorem solution (hc : ReadElsewhere D) {I : TwIn D} {t : TwPl D → TwPack D} {sd : D.what₂.places.Pl → Bool}
    (h : GoodData I t sd) (hr : ∀ w, RankTie (t w) (sd w.1) w.1)
    {ψ₀ : D.what₂.places.Pl → (G D.host.E D.nd.Om →* (D.what₂.LL)ˣ)} (hψ : IsCharOf t sd ψ₀) (hl : LocsCarry t sd ψ₀) :
    ∃ C : NChoice D, NChTie D C ∧ Records C t sd := by
  exact exists_tied_choice_of_reads hc (fun w => (h w).1) hr hψ hl
