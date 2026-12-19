-- Prove2me | solution 1 for CVQKD.Components.unconditionalEveColumn_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:42:46.469951+00:00
-- url     : https://prove2.me/submissions/d085ecde-b699-4b0f-b614-c5a566578392

import Definitions.hex_e6.hex_ad.Def_CVQKD_Components_ActualABKernel
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_c0.hex_48.Def_CVQKD_Components_OneCopyUnconditionalSpectrum
import Definitions.hex_49.hex_bb.Def_CVQKD_Components_RetainedDensity
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Theorems.hex_13.hex_74.Thm_CVQKD_Components_unconditionalEveColumn_gram

noncomputable section

/-! The actual unconditional one-copy Eve spectrum. The opposite marginal is
identified by full optical resolution; strictly zero columns are removed before
normalization, and no statement equates the two full kernel multiplicities. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem solution (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (k : ℕ × ℕ) :
    ‖unconditionalEveColumn Λ k‖ ^ 2 = unconditionalWeight Λ k := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), unconditionalEveColumn_gram Λ hΛ, if_pos rfl]
  rfl
