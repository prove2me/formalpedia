-- Prove2me | solution 2 for GlobalTheory.TwistChoice.Rebuild.tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:42:45.612283+00:00
-- url     : https://prove2.me/submissions/0e77c7fe-0edf-4395-b79d-a1c29e9de2cc

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_15.hex_ce.Thm_GlobalTheory_TwistChoice_exists_tied_choice_of_reads
import Theorems.hex_6c.hex_cc.Thm_GlobalTheory_TwistChoice_exists_heq
import Theorems.hex_4f.hex_4f.Thm_P2M_GlobalTheory_TwistChoice_exists_heq__f789af7baf9d
import Theorems.hex_a7.hex_2f.Thm_GlobalTheory_TwistChoice_Follows_trans
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_39.hex_94.Thm_GlobalTheory_TwistChoice_OverOnePair_trans
import Theorems.hex_ae.hex_c7.Thm_GlobalTheory_TwistChoice_SameExport_trans
import Theorems.hex_34.hex_3b.Thm_GlobalTheory_TwistChoice_SameField_basic
import Theorems.hex_b8.hex_5b.Thm_GlobalTheory_TwistChoice_same_basic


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
variable {D₀ D₁ : D7} {E₀ : IntegralHeckeForms.XD D₀} {E₁ : IntegralHeckeForms.XD D₁} {E : IntegralHeckeForms.XD D}
namespace GlobalTheory.TwistChoice
namespace Rebuild
theorem _root_.solution {𝒬 : ∀ D : D7, IntegralHeckeForms.XD D → Prop} {V : Set (TwPack D₁)} (h : Rebuild 𝒬 D₁ E₁ V) (hc : ReadElsewhere D₁) :
    RebuildTied (fun D _ E => 𝒬 D E) D₁ E₁ V := by
  intro t₁ sd₁ ψ₁ hV hs hψ
  obtain ⟨D, E, t, sd, ψ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h t₁ sd₁ ψ₁ hV hs hψ
  obtain ⟨e1, -, -, e2, e3⟩ := h3.basic h2.gal h2.set
  obtain ⟨f1, -, -, f2, -⟩ := same_basic h2.gal h2.set h2.frm
  have key : ∀ w : TwPl D, ∃ w₁ : TwPl D₁, HEq w₁.1 w.1 := fun w =>
    let ⟨w₁, hw⟩ := exists_heq' e1 w.1
    ⟨⟨w₁, (h3.tw _ _ hw).2 w.2⟩, hw⟩
  obtain ⟨C, hC, hC'⟩ := exists_tied_choice_of_reads (t := t) (sd := sd) (ψ₀ := ψ)
    (fun w hw => by
      obtain ⟨w₁, h₁⟩ := exists_heq' e1 w
      obtain ⟨i₁, b, hi⟩ := hc w₁ fun h => hw ((h3.tw _ _ h₁).1 h)
      obtain ⟨i, hi'⟩ := exists_heq f1 i₁
      exact ⟨i, b, ((e3 _ _ h₁).2.1 _ _ hi' b).1 hi⟩)
    (fun w => by
      obtain ⟨w₁, h₁⟩ := key w
      rw [← (h5 w₁ w h₁).2]
      exact ((e3 _ _ h₁).2.1 _ _ (f2 _ _ (h5 w₁ w h₁).1).1 _).1 (hs w₁).1)
    h7 ⟨(e2 _ _ h6).1 hψ.1, fun w hw => by
      obtain ⟨w₁, h₁⟩ := exists_heq' e1 w
      exact ((e2 _ _ h6).2 _ _ h₁).2 (hψ.2.1 w₁ fun h => hw ((h3.tw _ _ h₁).1 h)), fun w => by
      obtain ⟨w₁, h₁⟩ := key w
      rw [← (h5 w₁ w h₁).2]
      exact (e3 _ _ h₁).2.2 _ _ (h5 w₁ w h₁).1 _ _ _ ((e2 _ _ h6).2 _ _ h₁).1 (hψ.2.2 w₁)⟩ h8
  refine ⟨D, C, E, h1, h2, h3, h4, hC, fun w₁ w hw => ?_⟩
  have hw' : TwistedAt D w := (h3.tw _ _ hw).1 w₁.2
  exact ⟨(h5 w₁ ⟨w, hw'⟩ hw).1.trans (heq_of_eq (hC' ⟨w, hw'⟩).1.symm), (h5 w₁ ⟨w, hw'⟩ hw).2.trans (hC' ⟨w, hw'⟩).2.symm⟩
end Rebuild
end GlobalTheory.TwistChoice
