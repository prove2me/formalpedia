-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UGeo.Pm_idem
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T14:01:32.598162+00:00
-- url     : https://prove2.me/submissions/6d0c7b5d-b83d-4783-8a3f-03364029e855

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_d5.hex_95.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ParabolicSubgroupEquality
import Definitions.hex_a5.hex_79.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LineFacts
import Definitions.hex_e8.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HaarExistence
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.CompanionTheory.PSubFlag
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UGeo
variable {n : ℕ} {ε : Fin n → Bool} {A : Matrix (Fin n) (Fin n) ℂ}
local notation "hs" => Formalism.REAL.hs
theorem solution (hA : IsGrad ε A) : Pm A * Pm A = Pm A := by
  obtain ⟨-, -, h3, -⟩ := hA
  have e : A * A * (A * A) = A * A := by rw [← mul_assoc, h3]
  have e2 : A * (A * A) = A := by rw [← mul_assoc, h3]
  simp only [Pm]
  rw [smul_mul_smul_comm, sub_mul, mul_sub, mul_sub, e, mul_assoc, e2]
  have : A * A - A - (A - A * A) = (2 : ℂ) • (A * A - A) := by rw [two_smul]; abel
  rw [this, smul_smul]; norm_num
