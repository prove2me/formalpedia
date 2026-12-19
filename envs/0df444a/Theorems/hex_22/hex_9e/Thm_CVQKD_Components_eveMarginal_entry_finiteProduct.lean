-- Prove2me | Theorems.hex_22.hex_9e.Thm_CVQKD_Components_eveMarginal_entry_finiteProduct
-- name    : CVQKD.Components.eveMarginal_entry_finiteProduct
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:47.19261+00:00
-- url     : https://prove2.me/theorems/229ecea1-7adf-5350-8ac0-5e97afcb6801
-- title:
--   eve Marginal entry finite Product (Components.FiniteMarginalEntries)
-- statement:
--   In the `CVQKD.Components.FiniteMarginalEntries` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.eveMarginal_entry_finiteProduct`) establishes the formalized property **eve Marginal entry finite Product** within the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces framework.
--
--   Module context: Occupation matrix entries of the literal finite-copy Eve operators. The identities follow from the actual pure-vector coefficients and full marginal resolution; no Gaussianity or tensor identity is supplied as a new premise.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 5, importing 14 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.eveMarginal_entry_finiteProduct` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.eveMarginal_entry_finiteProduct (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (a b : Occupation (ABModes n)) : operator (eveMarginal n Λ) (occupationKet b) a = ∏ i : Fin n, operator (eveMarginal 1 Λ) (occupationKet (copyOccupationCopies n b i)) (copyOccupationCopies n a i)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/FiniteMarginalEntries.lean#L34-L42

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_ae.hex_33.Def_CVQKD_Components_FiniteColumnProducts
import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_da.hex_6f.Def_CVQKD_Components_FiniteCopyCoherent
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_49.hex_bb.Def_CVQKD_Components_RetainedDensity
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions

noncomputable section
/-! Occupation matrix entries of the literal finite-copy Eve operators.
The identities follow from the actual pure-vector coefficients and full marginal
resolution; no Gaussianity or tensor identity is supplied as a new premise. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem CVQKD.Components.eveMarginal_entry_finiteProduct (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (a b : Occupation (ABModes n)) :
    operator (eveMarginal n Λ) (occupationKet b) a = ∏ i : Fin n,
      operator (eveMarginal 1 Λ) (occupationKet (copyOccupationCopies n b i)) (copyOccupationCopies n a i) := by sorry
