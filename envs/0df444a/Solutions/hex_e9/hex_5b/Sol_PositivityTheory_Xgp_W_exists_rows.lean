-- Prove2me | solution 1 for PositivityTheory.Xgp.W.exists_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:41:14.01026+00:00
-- url     : https://prove2.me/submissions/5d6f43af-d431-4551-8b67-ee9d20b6403f

import Mathlib
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin
import Theorems.hex_48.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_main
import Theorems.hex_54.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_PB_IwBlock_main
import Theorems.hex_99.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_TorusAct_main
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {N j : ℕ}
namespace PositivityTheory.Xgp.W
theorem _root_.solution {k : Type} [Field k] (M : Matrix (Fin N) (Fin N) k) (hM : IsBlockDiag j M) (hd : M.det ≠ 0) :
    ∃ ρ : Fin N → Fin N, (∀ a, ((ρ a : ℕ) < N - j ↔ (a : ℕ) < N - j)) ∧ ∀ b : Fin N,
      ((M.submatrix ρ id).submatrix
        (Subtype.val : {a : Fin N // a ≤ b ∧ ((a : ℕ) < N - j ↔ (b : ℕ) < N - j)} → Fin N) Subtype.val).det ≠ 0 := by
  have main : ∀ n ≤ N, ∃ ρ : Fin N → Fin N, (∀ a, ((ρ a : ℕ) < N - j ↔ (a : ℕ) < N - j)) ∧ ∀ n' ≤ n,
      ∀ v : Fin N → k, (∀ a : Fin N, n' ≤ (a : ℕ) → v a = 0) → (∀ a : Fin N, (a : ℕ) < n' → (M *ᵥ v) (ρ a) = 0) →
        v = 0 := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨id, fun _ => Iff.rfl, fun n' hn' v hv _ => funext fun a => hv a (by omega)⟩
    | succ n ih =>
      intro hn
      obtain ⟨ρ, hρ, H⟩ := ih (by omega)
      let b : Fin N := ⟨n, by omega⟩
      by_cases hex : ∃ v : Fin N → k, (∀ a : Fin N, n + 1 ≤ (a : ℕ) → v a = 0) ∧
          (∀ a : Fin N, (a : ℕ) < n → (M *ᵥ v) (ρ a) = 0) ∧ v ≠ 0
      · obtain ⟨v, hv1, hv2, hv0⟩ := hex
        have hvb : v b ≠ 0 := fun e => hv0 (H n le_rfl v (fun a ha => by
          rcases Nat.lt_or_ge n a with h | h
          · exact hv1 a h
          · rw [show a = b from Fin.ext (le_antisymm h ha)]; exact e) hv2)
        let v' : Fin N → k := fun a => if ((a : ℕ) < N - j ↔ (b : ℕ) < N - j) then v a else 0
        have hv' : M *ᵥ v' ≠ 0 := fun e => hvb (by
          have := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hd e) b
          simpa [v'] using this)
        obtain ⟨r, hr⟩ := Function.ne_iff.1 hv'
        have hrb : ((r : ℕ) < N - j ↔ (b : ℕ) < N - j) := by
          by_contra hc
          refine hr (show ∑ c, M r c * v' c = 0 from Finset.sum_eq_zero fun c _ => ?_)
          by_cases e : ((c : ℕ) < N - j ↔ (b : ℕ) < N - j)
          · show M r c * _ = 0
            rw [hM r c fun e' => hc (e'.trans e), zero_mul]
          · show _ * v' c = 0
            simp only [v', if_neg e, mul_zero]
        have hr' : (M *ᵥ v) r ≠ 0 := by
          refine fun e => hr (Eq.trans (show ∑ c, M r c * v' c = ∑ c, M r c * v c from
            Finset.sum_congr rfl fun c _ => ?_) e)
          by_cases e : ((c : ℕ) < N - j ↔ (b : ℕ) < N - j)
          · show _ * v' c = _
            simp only [v', if_pos e]
          · show M r c * _ = M r c * _
            rw [hM r c fun e' => e (e'.symm.trans hrb), zero_mul, zero_mul]
        have hup : ∀ a : Fin N, (a : ℕ) < n → Function.update ρ b r a = ρ a := fun a ha =>
          Function.update_of_ne (fun e => by rw [e] at ha; exact lt_irrefl _ ha) _ _
        refine ⟨Function.update ρ b r, fun a => ?_, fun n' hn' w hw1 hw2 => ?_⟩
        · by_cases e : a = b
          · rw [e, Function.update_self]; exact hrb
          · rw [Function.update_of_ne e]; exact hρ a
        · rcases Nat.lt_or_ge n' (n + 1) with h | h
          · exact H n' (by omega) w hw1 fun a ha => by rw [← hup a (by omega)]; exact hw2 a ha
          · obtain rfl : n' = n + 1 := by omega
            have h0 := H n le_rfl (w - (w b / v b) • v) (fun a ha => by
              rcases Nat.lt_or_ge n a with h | h
              · simp [hv1 a h, hw1 a h]
              · rw [show a = b from Fin.ext (le_antisymm h ha)]
                simp [div_mul_cancel₀ _ hvb]) fun a ha => by
              have := hw2 a (by omega)
              rw [hup a ha] at this
              rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, this, hv2 a ha, smul_zero, sub_zero]
            have h1 := sub_eq_zero.1 h0
            have h2 := hw2 b (by simp [b])
            rw [Function.update_self, h1, mulVec_smul, Pi.smul_apply, smul_eq_mul] at h2
            rw [h1, (mul_eq_zero.1 h2).resolve_right hr', zero_smul]
      · push Not at hex
        refine ⟨ρ, hρ, fun n' hn' w hw1 hw2 => ?_⟩
        rcases Nat.lt_or_ge n' (n + 1) with h | h
        · exact H n' (by omega) w hw1 hw2
        · obtain rfl : n' = n + 1 := by omega
          exact hex w hw1 fun a ha => hw2 a (by omega)
  obtain ⟨ρ, hρ, H⟩ := main N le_rfl
  refine ⟨ρ, hρ, fun b h0 => ?_⟩
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  let P : Fin N → Prop := fun a => a ≤ b ∧ ((a : ℕ) < N - j ↔ (b : ℕ) < N - j)
  let v : Fin N → k := fun a => if h : P a then w ⟨a, h⟩ else 0
  have hv := H (b + 1) b.2 v (fun a ha => dif_neg fun h => by have : (a : ℕ) ≤ b := h.1; omega) fun a ha => by
    have e1 : (M *ᵥ v) (ρ a) = ∑ c : {c // P c}, M (ρ a) c * w c := by
      show ∑ c, M (ρ a) c * v c = _
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P,
        Finset.sum_eq_zero (s := Finset.univ.filter fun c => ¬ P c) (fun c hc => by
          rw [show v c = 0 from dif_neg (Finset.mem_filter.1 hc).2, mul_zero]), add_zero,
        Finset.sum_subtype (p := P) _ (by simp)]
      exact Finset.sum_congr rfl fun c _ => by rw [show v c = w c from dif_pos c.2]
    rw [e1]
    by_cases e : ((a : ℕ) < N - j ↔ (b : ℕ) < N - j)
    · exact congrFun hw ⟨a, (by omega : (a : ℕ) ≤ b), e⟩
    · exact Finset.sum_eq_zero fun c _ => by
        rw [hM _ _ fun e' => e ((hρ a).symm.trans (e'.trans c.2.2)), zero_mul]
  refine hw0 (funext fun c => ?_)
  have := congrFun hv c
  rwa [show v c = w c from dif_pos c.2] at this
end PositivityTheory.Xgp.W
