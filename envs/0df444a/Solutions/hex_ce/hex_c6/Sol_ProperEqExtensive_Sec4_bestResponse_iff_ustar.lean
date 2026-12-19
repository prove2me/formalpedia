-- Prove2me | solution 1 for ProperEqExtensive.Sec4.bestResponse_iff_ustar
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:59:29.718989+00:00
-- url     : https://prove2.me/submissions/6a905652-80b5-4d80-af9b-8098d0b2de5f

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_f0.hex_1e.Thm_ProperEqExtensive_Sec21_U_eq_ip_uvec
import Theorems.hex_cb.hex_fc.Thm_ProperEqExtensive_Sec4_ustar_root_isGreatest

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem bestResponse_iff_ustar' (Γ : EFG) (i : Fin Γ.n) (x : Γ.Profile) (hx : x i ∈ (Γ.T i).seqPoly) :
    (∀ y ∈ (Γ.T i).seqPoly, Γ.U i (Function.update x i y) ≤ Γ.U i x) ↔
      Γ.U i x = (Γ.T i).ustar (Γ.uvec i x) (Γ.T i).root := by
  obtain ⟨⟨y0, hy0, hy0v⟩, hub⟩ := ustar_root_isGreatest (Γ.T i) (Γ.uvec i x)
  have hU : Γ.U i x = ip (Γ.uvec i x) (x i) := (Sec21.U_eq_ip_uvec Γ i x (x i)).2
  have hle : Γ.U i x ≤ (Γ.T i).ustar (Γ.uvec i x) (Γ.T i).root := hU ▸ hub ⟨x i, hx, rfl⟩
  constructor
  · intro h
    refine le_antisymm hle ?_
    have := h y0 hy0
    rw [(Sec21.U_eq_ip_uvec Γ i x y0).1] at this
    simp only at hy0v
    linarith
  · intro h y hy
    rw [(Sec21.U_eq_ip_uvec Γ i x y).1, h]
    exact hub ⟨y, hy, rfl⟩

end ProperEqExtensive.Sec4

open ProperEqExtensive in
theorem solution (Γ : EFG) (i : Fin Γ.n) (x : Γ.Profile) (hx : x i ∈ (Γ.T i).seqPoly) :
    (∀ y ∈ (Γ.T i).seqPoly, Γ.U i (Function.update x i y) ≤ Γ.U i x) ↔
      Γ.U i x = (Γ.T i).ustar (Γ.uvec i x) (Γ.T i).root :=
  ProperEqExtensive.Sec4.bestResponse_iff_ustar' Γ i x hx
