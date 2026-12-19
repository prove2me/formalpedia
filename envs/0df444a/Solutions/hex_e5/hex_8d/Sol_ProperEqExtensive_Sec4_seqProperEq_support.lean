-- Prove2me | solution 1 for ProperEqExtensive.Sec4.seqProperEq_support
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:05:01.230587+00:00
-- url     : https://prove2.me/submissions/89d2cd4e-1561-448c-a861-c53a68c64b1b

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_24.hex_94.Thm_ProperEqExtensive_Sec21_U_uvec_continuous
import Theorems.hex_46.hex_a7.Thm_ProperEqExtensive_Sec4_ustar_lipschitz
import Theorems.hex_dd.hex_c5.Thm_ProperEqExtensive_Sec21_seqPoly_bounds

open Filter Topology

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem ustar_tendsto (Γ : EFG) (i : Fin Γ.n) (xt : ℕ → Γ.Profile) (x : Γ.Profile)
    (hlim : Tendsto xt atTop (𝓝 x)) (σ : Fin (Γ.T i).m) :
    Tendsto (fun t => (Γ.T i).ustar (Γ.uvec i (xt t)) σ) atTop
      (𝓝 ((Γ.T i).ustar (Γ.uvec i x) σ)) := by
  have hu : Tendsto (fun t => Γ.uvec i (xt t)) atTop (𝓝 (Γ.uvec i x)) :=
    ((Sec21.U_uvec_continuous Γ i).2.tendsto x).comp hlim
  have hs : Tendsto (fun t => ∑ k, |Γ.uvec i (xt t) k - Γ.uvec i x k|) atTop (𝓝 0) := by
    have : Tendsto (fun t => ∑ k, |Γ.uvec i (xt t) k - Γ.uvec i x k|) atTop
        (𝓝 (∑ k, |Γ.uvec i x k - Γ.uvec i x k|)) :=
      tendsto_finsetSum _ fun k _ =>
        ((tendsto_pi_nhds.1 hu k).sub tendsto_const_nhds).abs
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) hs
  rw [Real.norm_eq_abs]
  exact ustar_lipschitz _ _ _ σ

theorem seqProperEq_support' (Γ : EFG) (x : Γ.Profile) (hx : Γ.IsSeqProperEq x) (i : Fin Γ.n)
    (σ σ' : Fin (Γ.T i).m)
    (hlt : (Γ.T i).ustar (Γ.uvec i x) σ < (Γ.T i).ustar (Γ.uvec i x) σ') : x i σ = 0 := by
  obtain ⟨xt, εt, hpos, hε, hlim, hxt⟩ := hx
  have hd : Tendsto (fun t => (Γ.T i).ustar (Γ.uvec i (xt t)) σ' -
      (Γ.T i).ustar (Γ.uvec i (xt t)) σ) atTop
      (𝓝 ((Γ.T i).ustar (Γ.uvec i x) σ' - (Γ.T i).ustar (Γ.uvec i x) σ)) :=
    (ustar_tendsto Γ i xt x hlim σ').sub (ustar_tendsto Γ i xt x hlim σ)
  have hev : ∀ᶠ t in atTop, (Γ.T i).ustar (Γ.uvec i (xt t)) σ <
      (Γ.T i).ustar (Γ.uvec i (xt t)) σ' := by
    filter_upwards [hd.eventually (lt_mem_nhds (sub_pos.2 hlt))] with t ht
    linarith
  have hle : ∀ᶠ t in atTop, xt t i σ ≤ εt t := by
    filter_upwards [hev] with t ht
    have h1 := (hxt t i).2.2 σ σ' ht
    have h2 := ((Sec21.seqPoly_bounds _ _ (hxt t i).1).1 σ').2
    nlinarith [hpos t]
  have hc : Tendsto (fun t => xt t i σ) atTop (𝓝 (x i σ)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim i) σ
  have h1 : x i σ ≤ 0 := le_of_tendsto_of_tendsto hc hε hle
  have h2 : 0 ≤ x i σ := ge_of_tendsto hc (Eventually.of_forall fun t => ((hxt t i).2.1 σ).le)
  linarith

end ProperEqExtensive.Sec4

open ProperEqExtensive in
theorem solution (Γ : EFG) (x : Γ.Profile) (hx : Γ.IsSeqProperEq x) (i : Fin Γ.n)
    (σ σ' : Fin (Γ.T i).m)
    (hlt : (Γ.T i).ustar (Γ.uvec i x) σ < (Γ.T i).ustar (Γ.uvec i x) σ') : x i σ = 0 :=
  ProperEqExtensive.Sec4.seqProperEq_support' Γ x hx i σ σ' hlt
