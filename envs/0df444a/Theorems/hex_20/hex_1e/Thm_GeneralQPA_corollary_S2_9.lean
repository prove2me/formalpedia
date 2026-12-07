-- Prove2me | Theorems.hex_20.hex_1e.Thm_GeneralQPA_corollary_S2_9
-- name    : GeneralQPA.corollary_S2_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:24.22191+00:00
-- url     : https://prove2.me/theorems/201e6688-c9c5-5c6c-9843-a685fa186265
-- title:
--   Corollary S2.9 — utility component for removal from a single row
-- statement:
--   In the setting of Theorem S2.8, suppose all $m$ boxes are removed from a single row $\ell$, i.e. $\mathbf m=m\,e_\ell$ with $m\le\varsigma_\ell-\varsigma_{\ell+1}$. Then for every Gelfand–Tsetlin pattern $\{w\}\vdash[\varsigma]$,
--
--   $$f^{[\mu][m]}_{[\varsigma],\mathrm{all}}(\{w\})=\frac{\prod_{1\le j\le d-1}(\tilde w_{j,d-1}-\tilde w_{\ell,d})^{\overline{m}}}{\prod_{1\le j\le d,\ j\ne\ell}(\tilde w_{j,d}-\tilde w_{\ell,d}+1)^{\overline{m}}},\qquad \tilde w_{i,b}=w_{i,b}-i.$$
--
--   For the overhang removal rule in the regime $m\le\Delta_{k,k+1}$ this is the formula used throughout Sections S4 and S5.
--
--   Differences from the source:
--   - reading: 'the removal is restricted to a single row, m = Σ_ℓ m_ℓ e_ℓ' → m = m e_ℓ for one row ℓ, with m ≤ ∆_{ℓ,ℓ+1}; reason: a single-row removal vector, valid for [ς]
--   - encoding: utility component via CG coefficients → as in Theorem S2.8 (GT line and any SU(d)-intertwiner); reason: phases cancel
--   - encoding: d ≥ 1 implicit → hypothesis 1 ≤ d; reason: the target symbol must exist
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Corollary S2.9, p. 13 (PDF 29)

import Mathlib
import Definitions.hex_30.hex_13.Def_GeneralQPA_Channels

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Corollary S2.9, PDF 29. When all `m` boxes are removed from the single row `ℓ`
(`m ≤ ∆_{ℓ,ℓ+1}`), the utility component is
`Π_{j ≤ d−1} (w̃_{j,d−1} − w̃_{ℓ,d})^{\overline{m}} / Π_{j ≠ ℓ} (w̃_{j,d} − w̃_{ℓ,d} + 1)^{\overline{m}}`
(Eq. (S65)). -/
theorem corollary_S2_9 {d n : ℕ} (hd : 1 ≤ d) (ς : YD d) (hς : IsPartitionOf n ς) (ℓ : Fin d)
    (m : ℕ) (hm : ∀ h : ℓ.val + 1 < d, (m : ℤ) ≤ ς ℓ - ς (nextRow ℓ h))
    (w : Fin d → Fin d → ℤ) (hw : w ∈ gtPatterns ς) :
    utilityComponent ς (fun i => ς i - (m : ℤ) * unitVec ℓ i) m ⟨d - 1, by omega⟩ w =
      (∏ j ∈ Finset.univ.filter (fun j : Fin d => j.val + 1 < d),
          rising (((gtEntry w j.val (d - 2) - (j : ℤ)) - (ς ℓ - (ℓ : ℤ)) : ℤ) : ℝ) m) /
        ∏ j ∈ Finset.univ.erase ℓ,
          rising ((((ς j - (j : ℤ)) - (ς ℓ - (ℓ : ℤ)) + 1 : ℤ)) : ℝ) m := by sorry

end GeneralQPA
