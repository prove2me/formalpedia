-- Prove2me | Theorems.hex_1e.hex_e0.Thm_Airr_8NQBDM_ym83_iso_gain_2x4
-- name    : Airr_8NQBDM.ym83_iso_gain_2x4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T08:01:46.810659+00:00
-- url     : https://prove2.me/theorems/1ee0597a-40cd-5a2a-b58f-40da41790b5d
-- title:
--   Ym83 iso gain 2x4: Isotropic 6-plane gain for 2x4 loop: 4*(4+16)/(2+4)^2 = 80/36 = 20/9 > 2
-- statement:
--   Isotropic 6-plane gain for 2x4 loop: 4*(4+16)/(2+4)^2 = 80/36 = 20/9 > 2
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8NQBDM.ym83_iso_gain_2x4` from `src/lean/WilsonLoopCerts.lean` (`ARR-2026-7F4AQ1WAN58NQBDM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for Lattice Yang-Mills Rectangular Wilson Loops and Creutz Ratios: All-Coupling Reflection-Positivity Area Floors, Exact 2D SU(2) ", AIRR.SCIENCE record ARR-2026-7F4AQ1WAN58NQBDM, https://airr.science/papers/ARR-2026-7F4AQ1WAN58NQBDM/ (DOI: 10.5281/zenodo.24731457) â€” src/lean/WilsonLoopCerts.lean#L133-L133

import Definitions.hex_2d.hex_2e.Def_WilsonLoopCerts_8NQBDM

open Airr_8NQBDM

theorem Airr_8NQBDM.ym83_iso_gain_2x4 : ilt (2 * 9) 20 = true := by sorry
