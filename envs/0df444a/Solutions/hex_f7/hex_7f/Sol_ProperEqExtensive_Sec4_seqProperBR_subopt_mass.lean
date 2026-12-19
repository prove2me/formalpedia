-- Prove2me | solution 1 for ProperEqExtensive.Sec4.seqProperBR_subopt_mass
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:33:22.736806+00:00
-- url     : https://prove2.me/submissions/94277750-84dd-4040-b36b-3dc6ff2ff3b2

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem seqProperBR_subopt_mass' (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (x : Fin T.m → ℝ) (hx : T.IsSeqProperBR u ε x) :
    ∑ σ ∈ Finset.univ.filter (fun σ => ∃ σ', T.ustar u σ < T.ustar u σ'), x σ ≤ ε * T.m := by
  obtain ⟨hX, hpos, hord⟩ := hx
  -- every coordinate is at most 1 (depth induction along parents)
  have hle1 : ∀ σ, x σ ≤ 1 := by
    have key : ∀ n, ∀ σ, T.depth σ ≤ n → x σ ≤ 1 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro σ hσ
        rcases hd : T.dec σ with _ | j
        · rw [(T.dec_eq_none_iff σ).1 hd, hX.1]
        · have hp := hX.2.1 j
          have hmem : σ ∈ T.acts j := by simp [TFDP.acts, hd]
          have h1 : x σ ≤ ∑ τ ∈ T.acts j, x τ :=
            Finset.single_le_sum (fun τ _ => hX.2.2 τ) hmem
          have h2 : x (T.parent j) ≤ 1 :=
            ih _ (lt_of_lt_of_le (T.depth_lt σ j hd) hσ) _ le_rfl
          linarith
    exact fun σ => key _ σ le_rfl
  have hterm : ∀ σ ∈ Finset.univ.filter (fun σ => ∃ σ', T.ustar u σ < T.ustar u σ'), x σ ≤ ε := by
    intro σ hσ
    rw [Finset.mem_filter] at hσ
    obtain ⟨-, σ', hlt⟩ := hσ
    have h1 := hord σ σ' hlt
    have h2 := hle1 σ'
    nlinarith
  calc ∑ σ ∈ Finset.univ.filter (fun σ => ∃ σ', T.ustar u σ < T.ustar u σ'), x σ
      ≤ ∑ σ ∈ Finset.univ.filter (fun σ => ∃ σ', T.ustar u σ < T.ustar u σ'), ε :=
        Finset.sum_le_sum hterm
    _ = (Finset.univ.filter (fun σ => ∃ σ', T.ustar u σ < T.ustar u σ')).card * ε := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Finset.univ : Finset (Fin T.m)).card * ε := by
        gcongr
        exact Finset.filter_subset _ _
    _ = ε * T.m := by rw [Finset.card_univ, Fintype.card_fin, mul_comm]

end ProperEqExtensive.Sec4

open ProperEqExtensive in
theorem solution (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (x : Fin T.m → ℝ) (hx : T.IsSeqProperBR u ε x) :
    ∑ σ ∈ Finset.univ.filter (fun σ => ∃ σ', T.ustar u σ < T.ustar u σ'), x σ ≤ ε * T.m :=
  ProperEqExtensive.Sec4.seqProperBR_subopt_mass' T u ε hε x hx
