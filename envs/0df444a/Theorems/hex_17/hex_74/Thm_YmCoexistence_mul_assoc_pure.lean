-- Prove2me | Theorems.hex_17.hex_74.Thm_YmCoexistence_mul_assoc_pure
-- name    : YmCoexistence.mul_assoc_pure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:22:55.958983+00:00
-- url     : https://prove2.me/theorems/17740477-7611-5cb4-b716-68945cdd168d
-- title:
--   Mul assoc pure (ARR-2026-0T8P9VVFY69KYSKD)
-- statement:
--   Formalized theorem `YmCoexistence.mul_assoc_pure` from **Constructive Simultaneous Temporal Deconfinement and Spatial Confinement in (2+1)- and (3+1)-Dimensional Anisotropic SU(2) Lattice Yang-Mills Theory** (`ARR-2026-0T8P9VVFY69KYSKD`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CoexistenceCerts.lean` (`ARR-2026-0T8P9VVFY69KYSKD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Simultaneous Temporal Deconfinement and Spatial Confinement in (2+1)- and (3+1)-Dimensional Anisotropic SU(2) Lattice Yang-Mills Theory", AIRR.SCIENCE record ARR-2026-0T8P9VVFY69KYSKD, https://airr.science/papers/ARR-2026-0T8P9VVFY69KYSKD/ (DOI: 10.5281/zenodo.24651507) — src/lean/CoexistenceCerts.lean#L78-L83

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem YmCoexistence.mul_assoc_pure (a b c : Nat) : (a * b) * c = a * (b * c) := by sorry
