-- Prove2me | Theorems.hex_27.hex_fa.Thm_CVQKD_Components_normalizedFiniteCopyBobVector_coeff_product
-- name    : CVQKD.Components.normalizedFiniteCopyBobVector_coeff_product
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:47.144187+00:00
-- url     : https://prove2.me/theorems/27fa3344-8e93-53c4-aaf5-694b8900b2ca
-- title:
--   normalized Finite Copy Bob Vector coeff product (Components.FiniteCopyBobProduct)
-- statement:
--   In the `CVQKD.Components.FiniteCopyBobProduct` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.normalizedFiniteCopyBobVector_coeff_product`) establishes the formalized property **normalized Finite Copy Bob Vector coeff product** within the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces framework.
--
--   Module context: Products of the actual Bob-only partial-bra coefficients, followed by their proved positive probability normalization. Alice is still retained.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 5, importing 9 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.normalizedFiniteCopyBobVector_coeff_product` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.normalizedFiniteCopyBobVector_coeff_product (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) (a : Occupation (Fin n)) (e : Occupation (ABModes n)) : normalizedFiniteCopyBobVector n Λ y a e = ∏ i : Fin n, normalizedOneCopyBobVector Λ (recordCopy n y i) (outcomeOccupationCopies n a i) (copyOccupationCopies n e i)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/FiniteCopyBobProduct.lean#L57-L67

import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_da.hex_6f.Def_CVQKD_Components_FiniteCopyCoherent
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Products of the actual Bob-only partial-bra coefficients, followed by
their proved positive probability normalization. Alice is still retained. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

theorem CVQKD.Components.normalizedFiniteCopyBobVector_coeff_product (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n)
    (a : Occupation (Fin n)) (e : Occupation (ABModes n)) :
    normalizedFiniteCopyBobVector n Λ y a e = ∏ i : Fin n,
      normalizedOneCopyBobVector Λ (recordCopy n y i)
        (outcomeOccupationCopies n a i) (copyOccupationCopies n e i) := by sorry
