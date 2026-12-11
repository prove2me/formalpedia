-- Prove2me | Theorems.hex_26.hex_55.Thm_MFHeisGibbs_zero_temperature_relaxation_estimates
-- name    : MFHeisGibbs.zero_temperature_relaxation_estimates
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T06:58:49.294369+00:00
-- url     : https://prove2.me/theorems/26553ff3-39ef-563b-bec9-b73047c50b1f
-- title:
--   Uniform cold relaxation rate for coherent, Davies and OFT Heisenberg samplers
-- statement:
--   Fix $n\ge2$, $0<c_0\le c_-$ and a positive OFT elastic rate $b$. A common positive rate $\kappa\le\min(c_0^2,c_-^2,b)$ gives the spectral gap lower bound $\kappa/n$ for each of the three generators. For every $t\ge0$ its worst-case trace distance to the normalized ground projection is at most $6\exp(-\kappa t/n)$. This all-time bound combines cooling into the ground multiplet with angular heat decay there.
-- source:
--   Raikovich, Mák, Czabán and Gilyén, https://arxiv.org/abs/2610.06818, Theorem 3, Eqs. (108)–(111), and the spectral-gap argument following (112); the factor 6 is an all-time bound.

import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_c9.hex_83.Def_MFHeisGibbs_Mixing
import Definitions.hex_d8.hex_4e.Def_MFHeisGibbs_Gap
open Matrix

namespace MFHeisGibbs

theorem zero_temperature_relaxation_estimates (n : ℕ+) (hn : 2 ≤ (n:ℕ)) (c₀ cm b κ : ℝ) (hc : 0 < c₀) (hm : c₀ ≤ cm) (hb : 0 < b) (hk : 0 < κ) (hkC : κ ≤ c₀^2) (hkm : κ ≤ cm^2) (hkb : κ ≤ b) :
    ∀ L ∈ ({LCinf c₀ cm n, LDinf c₀ cm n, LFinf cm b n} : Set (Module.End ℂ (Op n))), κ/(n:ℝ) ≤ specGap L ∧ ∀ t : ℝ, 0 ≤ t → dL L t ≤ 6 * Real.exp (-(κ/(n:ℝ)*t)) := by sorry

end MFHeisGibbs
