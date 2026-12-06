-- Prove2me | solution 1 for GlobalTheory.LvT.StartTie.ForgetsFrames.up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:45:35.043867+00:00
-- url     : https://prove2.me/submissions/81add7a1-eb47-4804-aa1a-32aef08953e2

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_97.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalDilatedClass
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Theorems.hex_70.hex_88.Thm_GlobalTheory_LvT_StartTie_valAt_rep
import Theorems.hex_b9.hex_61.Thm_GlobalTheory_LvT_StartTie_up_match
import Theorems.hex_6a.hex_ac.Thm_GlobalTheory_LvT_StartTie_exists_pt
import Theorems.hex_3b.hex_06.Thm_GlobalTheory_LvT_StartTie_up_deco
import Theorems.hex_73.hex_77.Thm_GlobalTheory_LvT_StartTie_up_mem
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_7b.hex_ec.Thm_Formalism_MainNotions_FamCore_exists_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.StartTie
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 Matrix
variable {X : Fields} {n : ℕ} {ST SG Q Q' : Finset (HeightOneSpectrum (𝓞 X.E))} {T : ℕ}
  {y y' : Ys X n} {β β' : Type} {iβ : Fintype β} {jβ : DecidableEq β} {iβ' : Fintype β'} {jβ' : DecidableEq β'}
  {Λ : β → LevFam X.E X.K n SG} {Θ : β → LevQFam X.E X.K n Q} {pref : DecoF X.E n ST SG Q → Prop}
  {Λ' : β' → LevFam X.E X.K n SG} {Θ' : β' → LevQFam X.E X.K n Q'} {pref' : DecoF X.E n ST SG Q' → Prop}
  (σ : X.K →+* ℂ) (lam : X.Tau → DomWeight n)
variable {σ lam} {e : ((stepY ST y β Λ Θ pref).Cl → Fr X.emb σ n → ℂ) ≃ₗ[ℂ]
    ((stepY ST y' β' Λ' Θ' pref').Cl → Fr X.emb σ n → ℂ)}
namespace GlobalTheory.LvT.StartTie
namespace ForgetsFrames
theorem _root_.solution (he : ForgetsFrames σ lam e) (hy : ∀ N, y.ys N = {∅}) (b₀ : β)
    (hf : (stepY ST y β Λ Θ pref).Free) (hf' : (stepY ST y' β' Λ' Θ' pref').Free)
    (hA : (tdatY ST T y β Λ Θ pref).Ok T) (hT : (tdatY ST T y β Λ Θ pref).Tied T)
    (hA' : (tdatY ST T y' β' Λ' Θ' pref').Ok T) (hT' : (tdatY ST T y' β' Λ' Θ' pref').Tied T) (P : ST)
    (s : ∀ c, Finset ((tdatY ST T y β Λ Θ pref).lv P c)) (hs : ∀ c x, x ∈ s c ↔ (tdatY ST T y β Λ Θ pref).fv P c x = 1)
    (s' : ∀ c, Finset ((tdatY ST T y' β' Λ' Θ' pref').lv P c))
    (hs' : ∀ c x, x ∈ s' c ↔ (tdatY ST T y' β' Λ' Θ' pref').fv P c x = 1)
    {φ} (hφ : φ ∈ (stepY ST y β Λ Θ pref).Fi X.emb σ lam) :
    e (fun c => ∑ x ∈ s c, valAt (stepY ST y β Λ Θ pref) X.emb σ φ c.1 ((tdatY ST T y β Λ Θ pref).upPt P c x)) =
      fun c => ∑ x ∈ s' c,
        valAt (stepY ST y' β' Λ' Θ' pref') X.emb σ (e φ) c.1 ((tdatY ST T y' β' Λ' Θ' pref').upPt P c x) := by
  funext c
  obtain ⟨p, hp⟩ := exists_pt (Q := Q) hy (show PtY ST SG Q' y' from (stepY ST y' β' Λ' Θ' pref').rep c).1.1.deco
  refine (valAt_rep X.emb σ hf' _ c).symm.trans ((he _ (up_mem hf P s hφ) b₀ c.1 p _ hp).trans ?_)
  have hN := congrArg (fun d : DecoSet X.E n ST SG => d.1.N) hp
  have hF := congrArg (fun d : DecoSet X.E n ST SG => d.1.f P) hp
  refine up_match X.emb σ hf hA hT hA' hT' P s hs c (s' c) (hs' c) φ (e φ) b₀ p hN hF fun x hx h1 => ?_
  refine he φ hφ b₀ c.1 _ _ ?_
  exact (up_deco hT b₀ p P x hx h1).trans ((congrArg (fun d : DecoSet X.E n ST SG => d.up P (T : 𝓞 X.E) x) hp).trans
    (up_deco hT' c.1 _ P x (hN ▸ hx) ((congrFun hF x).symm.trans h1)).symm)
end ForgetsFrames
end GlobalTheory.LvT.StartTie
