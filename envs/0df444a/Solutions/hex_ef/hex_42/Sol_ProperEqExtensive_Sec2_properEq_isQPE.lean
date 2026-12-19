-- Prove2me | solution 1 for ProperEqExtensive.Sec2.properEq_isQPE
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:25:11.866479+00:00
-- url     : https://prove2.me/submissions/5eb4e274-d103-418b-973b-0de0aad4f4fb

import Mathlib
import Definitions.hex_df.hex_11.Def_ProperEqExtensive_QPE
import Theorems.hex_2e.hex_43.Thm_ProperEqExtensive_theorem_4_2

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

lemma seqBR_qpBR (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (x : Fin T.m → ℝ)
    (h : T.IsSeqProperBR u ε x) : T.IsQuasiPerfectBR u ε x := by
  obtain ⟨hx, hpos, hc⟩ := h
  refine ⟨hx, hpos, fun j a ha a' ha' hlt => ?_⟩
  have h1 := hc a a' hlt
  have h2 : x a' ≤ x (T.parent j) := by
    rw [hx.2.1 j]
    exact Finset.single_le_sum (fun i _ => hx.2.2 i) ha'
  calc x a ≤ ε * x a' := h1
    _ ≤ ε * x (T.parent j) := mul_le_mul_of_nonneg_left h2 hε

theorem properEq_isQPE' (Γ : EFG) (x : Γ.Profile) (h : Γ.IsNFProperEqPoint x) :
    Γ.IsQuasiPerfectEq x := by
  obtain ⟨xt, εt, hpos, hε, hx, hseq⟩ := (theorem_4_2.2 Γ x).2 h
  exact ⟨xt, εt, hpos, hε, hx, fun t i => seqBR_qpBR _ _ _ (hpos t).le _ (hseq t i)⟩

end ProperEqExtensive.Sec2

open ProperEqExtensive in
theorem solution (Γ : EFG) (x : Γ.Profile) (h : Γ.IsNFProperEqPoint x) :
    Γ.IsQuasiPerfectEq x :=
  ProperEqExtensive.Sec2.properEq_isQPE' Γ x h
