-- Prove2me | solution 1 for GlobalTheory.CompHt.IsImageDeg.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:14:32.999243+00:00
-- url     : https://prove2.me/submissions/63254af2-e45b-4aff-bbe3-fa6953fc258c

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Theorems.hex_65.hex_40.Thm_GlobalTheory_CompHt_isChowFormInt_basis
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_47.hex_b6.Thm_GlobalTheory_Chow_IsBlockHomogeneous_unique
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHt
open MvPolynomial NumberField Module Filter Topology GlobalTheory.ChowHt
open scoped ENNReal
variable {K V Ω : Type} [Field K] [AddCommGroup V] [Module K V] [Field Ω] [Algebra K Ω]
namespace GlobalTheory.CompHt
namespace IsImageDeg
theorem _root_.solution {ev : V →ₗ[K] Ω} {D δ δ' : ℕ} (h : IsImageDeg ev D δ) (h' : IsImageDeg ev D δ') : δ = δ' := by
  obtain ⟨N, b, f, hf⟩ := h
  obtain ⟨N', b', f', hf'⟩ := h'
  exact ((isChowFormInt_basis ev b b' hf).unique hf').1
end IsImageDeg
end GlobalTheory.CompHt
