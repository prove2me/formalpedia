-- Prove2me | Theorems.hex_31.hex_20.Thm_CVQKD_Fock_normalizedCoherent_copy_split
-- name    : CVQKD.Fock.normalizedCoherent_copy_split
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:03.640564+00:00
-- url     : https://prove2.me/theorems/31207c93-6cb4-5abc-b3c1-defe8d9e19bc
-- title:
--   normalized Coherent copy split (Fock.CoherentTensor)
-- statement:
--   In the `CVQKD.Fock.CoherentTensor` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Fock.normalizedCoherent_copy_split`) establishes the following result: The normalized physical copy tensor identity, with an explicit site/bank regrouping.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 6 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Fock.normalizedCoherent_copy_split` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Fock.normalizedCoherent_copy_split (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (A : ParameterMatrix) (hA : (1 - A * A.conjTranspose).PosDef) : modeRename (splitModes n m) (normalizedCoherent (n + m) A) = modeUnionTensorIsometry (normalizedCoherent n A ⊗ₜ[ℂ] normalizedCoherent m A)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Fock/CoherentTensor.lean#L45-L58

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_45.hex_90.Def_CVQKD_Fock_CopyTensor
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor

noncomputable section
/-! Full coherent copy tensor identification through physical occupation coordinates.
Scalar coordinate series are absolutely summable because their actual Hilbert
series converge; no absolute summability of Hilbert norms is assumed. -/
open scoped BigOperators ComplexOrder TensorProduct
open CVQKD
open CVQKD.Fock

theorem CVQKD.Fock.normalizedCoherent_copy_split (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (A : ParameterMatrix) (hA : (1 - A * A.conjTranspose).PosDef) :
    modeRename (splitModes n m) (normalizedCoherent (n + m) A) =
      modeUnionTensorIsometry (normalizedCoherent n A ⊗ₜ[ℂ] normalizedCoherent m A) := by sorry
