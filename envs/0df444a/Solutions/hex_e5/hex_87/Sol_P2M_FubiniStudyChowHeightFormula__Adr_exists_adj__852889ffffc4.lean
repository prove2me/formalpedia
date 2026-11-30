-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_exists_adj__852889ffffc4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:54:46.179705+00:00
-- url     : https://prove2.me/submissions/c6d93c2b-10f8-41a2-b467-e15fca4b4529

import Mathlib
import Definitions.hex_4b.hex_5b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_CompF
import Definitions.hex_6e.hex_12.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_RingTrunc
import Definitions.hex_73.hex_5b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsAdjOne
import Theorems.hex_d9.hex_c3.Thm_P2M_FubiniStudyChowHeightFormula__Adr_exists_trunc_e10127ca3283
import Theorems.hex_61.hex_4b.Thm_P2M_FubiniStudyChowHeightFormula__Adr_exists_adj_one_70091be529df
import Theorems.hex_67.hex_1f.Thm_GlobalTheory_CechDR_IsPull1_zero
import Theorems.hex_1a.hex_79.Thm_GlobalTheory_CechDR_IsPull2_zero
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_d6.hex_7e.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Tag_comp_f_52f2fac65e93
import Theorems.hex_a3.hex_86.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Tag_id_f_012b2d1c0ce3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] P2M_FubiniStudyChowHeightFormula__Adr_Tag_comp_f_52f2fac65e93
attribute [local simp] P2M_FubiniStudyChowHeightFormula__Adr_Tag_id_f_012b2d1c0ce3



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R : Type} [CommRing R] {I : Ideal R} {X : Scheme.{0}} {κ : DividedPowers I} {s : X ⟶ Sp R}
namespace FubiniStudyChowHeightFormula₂.Adr
theorem _root_.solution (S : Thick (dp0 R) s) (hS : InN κ S) (d n : ℕ) (hn : 1 ≤ n) :
    ∃ (P : Thick (dp0 R) s) (i : S ⟶ P) (y : Fin d → P.B), InN κ P ∧ IsLev P.δ n ∧ (∀ k, y k ∈ P.J) ∧
      ∀ (V : Thick (dp0 R) s), IsLev V.δ n → ∀ (φ : S ⟶ V) (z : Fin d → V.B), (∀ k, z k ∈ V.J) →
        ∃! ψ : P ⟶ V, i ≫ ψ = φ ∧ ∀ k, ψ.φ (y k) = z k := by
  induction d with
  | zero =>
    obtain ⟨P, i, hP, hlev, huniv⟩ := exists_trunc S hS n hn
    refine ⟨P, i, Fin.elim0, hP, hlev, fun k ↦ Fin.elim0 k, ?_⟩
    intro V hV φ z _
    obtain ⟨ψ, hψ, huniq⟩ := huniv V hV φ
    exact ⟨ψ, ⟨hψ, fun k ↦ Fin.elim0 k⟩, fun ψ' h ↦ huniq ψ' h.1⟩
  | succ d ih =>
    obtain ⟨P, i, y, hP, hlev, hy, huniv⟩ := ih
    obtain ⟨Q, j, w, hQ, hlevQ, hw, hunivQ⟩ := exists_adj_one P hP n hn
    refine ⟨Q, i ≫ j, Fin.cons w (fun k ↦ j.φ (y k)), hQ, hlevQ, ?_, ?_⟩
    · intro k
      refine Fin.cases ?_ (fun k ↦ ?_) k
      · simpa using hw
      · simp only [Fin.cons_succ]
        exact j.dp.ideal_comp (Ideal.mem_map_of_mem _ (hy k))
    · intro V hV φ z hz
      obtain ⟨ψ₁, ⟨hψ₁, hψ₁y⟩, huniq₁⟩ := huniv V hV φ (fun k ↦ z k.succ) (fun k ↦ hz k.succ)
      obtain ⟨ψ, ⟨hψ, hψw⟩, huniq⟩ := hunivQ V hV ψ₁ (z 0) (hz 0)
      refine ⟨ψ, ⟨?_, ?_⟩, ?_⟩
      · rw [Category.assoc, hψ, hψ₁]
      · intro k
        refine Fin.cases ?_ (fun k ↦ ?_) k
        · simpa using hψw
        · simp only [Fin.cons_succ]
          rw [← Thick.comp_φ, hψ]
          exact hψ₁y k
      · rintro ψ' ⟨hψ', hψ'y⟩
        have h1 : j ≫ ψ' = ψ₁ := by
          refine huniq₁ (j ≫ ψ') ⟨?_, fun k ↦ ?_⟩
          · rw [← Category.assoc]
            exact hψ'
          · rw [Thick.comp_φ]
            have := hψ'y k.succ
            simpa only [Fin.cons_succ] using this
        refine huniq ψ' ⟨h1, ?_⟩
        have := hψ'y 0
        simpa only [Fin.cons_zero] using this
end FubiniStudyChowHeightFormula₂.Adr
