-- Prove2me | Theorems.hex_47.hex_a6.Thm_CollectivityEntanglement_proposition_12
-- name    : CollectivityEntanglement.proposition_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:36:24.612664+00:00
-- url     : https://prove2.me/theorems/47a6106a-8ac3-54b7-bead-a6028ee82981
-- title:
--   Proposition 12 — the closed MFRG induction for D/2 < α < (D+1)/2
-- statement:
--   Assume the microscopic hypotheses and D/2 < α < (D+1)/2; fix ν, p, z as in (S.488)-(S.489) and a regular exact blocking hierarchy (S.490). With C_ind, K from (S.535), (S.537) there is n0 such that for n ≥ n0 the MFRG construction is well defined through s_fin and at every defined scale: J^{(s)} = c_int^sJ_Kz^s, ḡ^{(s)} ≤ ∆C_ind^{s+1}, ∆^{(s)} ≥ ∆/2; q_{s,*} ≤ C_ind^{s+1}[n^{(s)}]^{−2β}, p_{0,i}^{(s)} > 1/2, log d^{(s)} ≤ C_ind^{s+1}log(en); ϵ_s ≤ [n^{(s)}]^{−p} (0 ≤ s < s_fin) and ‖|Ω⟩ − V†_{0→s}|Ω^{(s)}⟩‖ ≤ Σ_{t<s}ϵ_t; and for every step s → s+1 each child satisfies ⟨0_j^{(s+1)}|V_{s+1,j}Q_i^{(s)}V†_{s+1,j}|0_j^{(s+1)}⟩ ≤ 2(q_{s,*} + ϵ_s) ≤ 4C_ind^{s+1}[n^{(s)}]^{−2β}.
--
--   Differences from the source:
--   - reading: ḡ := g₀ + Jγ₀ of the given H (Eq. (S.10)) and ∆ the gap of H, both fixed independently of n → ḡ any fixed upper bound on g₀ + Jγ₀ (‖h_i‖ + J n^{−β}Σ_{j≠i′}µ_{i′j}r_{i′j}^{−α} ≤ ḡ for all i, i′) and ∆ any fixed lower bound on the gap (H − E₀ ≥ ∆(1 − |Ω⟩⟨Ω|)); reason: Supplementary Note 1 A fixes ḡ and "the gap lower bound ∆" independently of n; the exact values are admissible choices, so the reading specializes to the printed statement
--   - encoding: coupling constant J (positive, fixed) → 0 ≤ J; reason: nondegeneracy condition: for J < 0 the Kac bound (S.7) cannot hold for n ≥ 2, so no instance is excluded
--   - encoding: stage lattices Λ^{(s)}, local spaces K_{s,i}, block maps V_{s+1,j}, effective terms (S.246) → Skeleton/Hierarchy data; effective terms written on the full stage-(s+1) space as V_{s+1}H́^{(s)}_{L_j}V_{s+1}† and V_{s+1}H́^{(s)}_{L_j,L_j′}V_{s+1}†; descendants D_{k←s}(v) computed from the parent maps; reason: Lean convention; the other block coisometries contribute V V† = 1, so these are the local terms ⊗ identity, same instances
--   - encoding: "the MFRG construction is well defined through s_fin"; ϵ_s for normalized ground states phased as in Lemma 6 → every valid regular hierarchy whose reference vectors at each stage are top eigenvectors of some ground vector of that stage; conclusion: ∃ unit vectors Ω^{(s)} (Ω^{(0)} = Ω) that are the unique ground states with gap ≥ ∆/2, ϵ_s := ‖Ω^{(s)} − V_{s+1}†Ω^{(s+1)}‖; reason: the paper’s construction chooses the reference vectors from the unique stage ground states; the existential fixes the phases
--   - reading: J^{(s)} = c_int^sJ_Kz^s (S.529) and ḡ^{(s)} of Eq. (S.257) → ‖h^{(s)}_{ij}‖ ≤ J^{(s)} r_{ij}^{−α}/[n^{(s)}]^β with J^{(s)} = c_int^sJ_Kz^s and the admissible choice ḡ^{(s)} := max_i‖h^{(s)}_i‖ + J^{(s)}γ^{(s)}_0 of Eq. (S.260); reason: the proof uses exactly these choices (pp. 72-73)
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Proposition 12, p. 57 (PDF 72)

import Mathlib
import Definitions.hex_89.hex_f5.Def_CollectivityEntanglement_Induction

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Proposition 12 (Supplementary p. 57, PDF 72). Assume the microscopic hypotheses and
`D/2 < α < (D+1)/2`; fix `ν, p, z` as in Eqs. (S.488)-(S.489) and a regular exact blocking hierarchy
(S.490), stopped at `s_fin` (Eq. (S.492), `T_n = log(en)^K`). With `C_ind`, `K` of Eqs. (S.535),
(S.537) there is `n₀` such that for `n ≥ n₀` the MFRG construction (reference vectors the top local
eigenvectors of a stage ground state) is well defined through `s_fin` and at every defined scale:
`J^{(s)} = c_int^s J_K z^s` is a Kac bound, `ḡ^{(s)} ≤ ∆C_ind^{s+1}`, `∆^{(s)} ≥ ∆/2` (unique ground
state); `q_{s,*} ≤ C_ind^{s+1}[n^{(s)}]^{−2β}`, `p^{(s)}_{0,i} > 1/2`, `log d^{(s)} ≤ C_ind^{s+1}log(en)`;
`ϵ_s ≤ [n^{(s)}]^{−p}` (`s < s_fin`) and `‖|Ω⟩ − V_{0→s}†|Ω^{(s)}⟩‖ ≤ Σ_{t<s}ϵ_t`; and each child satisfies
`⟨0_j^{(s+1)}|V_{s+1,j}Q_i^{(s)}V_{s+1,j}†|0_j^{(s+1)}⟩ ≤ 2(q_{s,*}+ϵ_s) ≤ 4C_ind^{s+1}[n^{(s)}]^{−2β}`. -/
theorem proposition_12 (D d : ℕ) (α J μ0 gbar Δ ν p cb : ℝ) (hD : 1 ≤ D)
    (hαlow : (D : ℝ) / 2 < α) (hαup : α < (D + 1) / 2) (hd : 2 ≤ d) (hJ : 0 ≤ J) (hμ0 : 1 ≤ μ0)
    (hΔ : 0 < Δ) (hν : 0 < ν) (hν1 : ν < beta D α) (hν2 : ν < 4 * beta D α ^ 2) (hp : 3 ≤ p)
    (hcb : 0 < cb) :
    let z := zInd D α ν p
    let Ci := Cind D d α J μ0 gbar Δ z
    let K := Kstop D d α J μ0 gbar Δ ν z
    ∃ n0 : ℕ, ∀ (bc : BC) (ℓΛ : ℕ), n0 ≤ nSites D ℓΛ →
    ∀ (h : TwoLocal (microDims D ℓΛ d)) (Ω : Vec (microDims D ℓΛ d)) (E : ℝ),
      MicroAssump bc α J μ0 gbar Δ h Ω E →
    ∀ H : Hierarchy D ℓΛ d, H.IsValid → H.skel.IsRegular ν cb z →
      H.skel.StopsAt (logen (nSites D ℓΛ) ^ K) →
      (∀ s, s ≤ H.skel.depth → ∃ ψ, IsGroundVec (H.stageH h s).ham ψ ∧ IsRefOf ψ (H.ref s)) →
    ∃ Ωs : (s : ℕ) → Vec (H.dims s), Ωs 0 = Ω ∧ ∀ s, s ≤ H.skel.depth →
      let hs := H.stageH h s
      let Js : ℝ := cint D α ^ s * JK J μ0 * (z : ℝ) ^ s
      let ϵ : ℕ → ℝ := fun t => vnorm (Ωs t - (H.Vstep t)ᴴ *ᵥ Ωs (t + 1))
      (∀ i j : H.skel.Site s, i ≠ j → opNorm (hs.h2 i j) ≤ stageKac bc α Js 1 i j) ∧
      (⨆ i, opNorm (hs.h1 i)) + Js * gamma0 bc D (H.skel.side s) α 1 ≤ Δ * Ci ^ (s + 1) ∧
      IsGappedGroundState hs.ham (Ωs s) (E0 hs.ham) (Δ / 2) ∧
      qStar (Ωs s) ≤ Ci ^ (s + 1) * (H.skel.nS s : ℝ) ^ (-(2 * beta D α)) ∧
      (∀ i, 1 / 2 < lamMax (siteState (Ωs s) i)) ∧
      Real.log (H.dMax s) ≤ Ci ^ (s + 1) * logen (nSites D ℓΛ) ∧
      vnorm (Ωs 0 - (H.Vto 0 s)ᴴ *ᵥ Ωs s) ≤ ∑ t ∈ Finset.range s, ϵ t ∧
      (s < H.skel.depth →
        ϵ s ≤ (H.skel.nS s : ℝ) ^ (-p) ∧
        ∀ (j : H.skel.Site (s + 1)) (i : H.skel.Site s) (hi : i ∈ H.skel.blockSet s j),
          (expect (H.V s j * Qproj (ι := ↥(H.skel.blockSet s j)) (dims := fun i => H.dims s i) (fun i => H.ref s i) ⟨i, hi⟩ * (H.V s j)ᴴ) (H.ref (s + 1) j)).re ≤ 2 * (qStar (Ωs s) + ϵ s) ∧
          2 * (qStar (Ωs s) + ϵ s) ≤ 4 * Ci ^ (s + 1) * (H.skel.nS s : ℝ) ^ (-(2 * beta D α))) := by sorry

end CollectivityEntanglement
