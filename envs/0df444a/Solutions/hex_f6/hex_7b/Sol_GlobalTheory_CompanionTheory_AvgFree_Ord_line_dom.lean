-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AvgFree.Ord.line_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:04:49.638949+00:00
-- url     : https://prove2.me/submissions/5eb30a28-6fd6-472f-bea8-1e408cd3cb93

import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
import Definitions.hex_71.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralClosureCompletedCMAlgebraCompactOpen
import Definitions.hex_2a.hex_d2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DictionaryStatement
import Definitions.hex_2f.hex_76.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_SpectralNormIntegrality_SpecInt
import Definitions.hex_1e.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOrderDataExistAtPlace
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AvgFree GlobalTheory.CompanionTheory.AvgFree.Ord
open MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace GlobalTheory.CompanionTheory.AvgFree.Ord
theorem _root_.solution {k K : Type} [Field k] [CommRing K] [Algebra k K] (φ : K →ₐ[k] k) (e : K) (he : φ e = 1)
    (hl : ∀ x, e * x = φ x • e) (x y : K) (h : (e * x) * (e * y) = 0) : e * x = 0 ∨ e * y = 0 := by
  have hee : e * e = e := by rw [hl e, he, one_smul]
  rw [hl x, hl y, smul_mul_smul_comm, hee, smul_eq_zero] at h
  rw [hl x, hl y]
  rcases h with h | h
  · rcases mul_eq_zero.1 h with h | h
    · left; rw [h, zero_smul]
    · right; rw [h, zero_smul]
  · left; rw [h, smul_zero]
end GlobalTheory.CompanionTheory.AvgFree.Ord
