-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaBound.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:17:19.168213+00:00
-- url     : https://prove2.me/submissions/ee4c795a-837d-4fb7-9558-e230b10a257e

import Mathlib
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_c3.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentIdealRat
import Definitions.hex_50.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedRankinSelbergLocalFactor
import Definitions.hex_bd.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsStdInvAndTrivialAndNontrivial
import Definitions.hex_56.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitOrInertOfUnramified
import Definitions.hex_92.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnramifiedCharCompUnitsMap
import Definitions.hex_de.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulIntInd
import Definitions.hex_3e.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnlHolds
import Definitions.hex_18.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedWhittakerSphericalSpanStatement
import Definitions.hex_73.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactWhittakerMemSphericalSpanStatement
import Definitions.hex_ec.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticResidueCardStatement
import Definitions.hex_30.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSphericalWhittakerDiagLe
import Theorems.hex_7c.hex_25.Thm_GlobalTheory_CompanionTheory_ThetaBound_norm_spherical_whittaker_diag_le
import Theorems.hex_a7.hex_d9.Thm_GlobalTheory_CompanionTheory_ThetaBound_exists_bad
import Theorems.hex_c2.hex_85.Thm_GlobalTheory_CompanionTheory_ThetaBound_eq_sph_of_mem
import Theorems.hex_48.hex_0d.Thm_GlobalTheory_CompanionTheory_ThetaBound_exists_params
import Theorems.hex_7a.hex_53.Thm_GlobalTheory_CompanionTheory_StdAddChar_isStd_inv_and_trivial_and_nontrivial
import Theorems.hex_45.hex_11.Thm_GlobalTheory_CompanionTheory_StdCharQ_stdChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md KA lc)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.GL2Factorization
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaBound
namespace GlobalTheory.CompanionTheory.ThetaBound
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
    ∀ c : HeckeCharacter K, ∃ Bd : Finset Pl, ∀ v ∉ Bd,
    ∀ (W' : GL (Fin 2) (Qv v) → ℂ) (e : ℂ), InThE c v W' e → SphN W' → ∀ (m : ℕ) (n : ℤ),
      ‖W' (d2 (unifUnit (Qv v) ^ ((m : ℤ) + n)) (unifUnit (Qv v) ^ n))‖ ≤ (m : ℝ) + 1 := by
  intro K _ _ hd c
  obtain ⟨Bd, hBd⟩ := exists_bad K hd c
  refine ⟨Bd, fun v hv W' e hth hsph m n => ?_⟩
  obtain ⟨y, hy, hm⟩ := exists_params hd c v (hBd v hv) W' e hth
  have hψ : IsStd (GP.psiF v) := GlobalTheory.CompanionTheory.StdCharQ.stdChar v
  have hχ : IsStd (GP.psiF v)⁻¹ := (GlobalTheory.CompanionTheory.StdAddChar.isStd_inv_and_trivial_and_nontrivial (Qv v) _ hψ).1
  obtain ⟨-, h1, -⟩ := GlobalTheory.CompanionTheory.StdAddChar.isStd_inv_and_trivial_and_nontrivial (Qv v) _ hχ
  rw [eq_sph_of_mem W' hsph y hm]
  exact norm_spherical_whittaker_diag_le h1 y hy m n
end GlobalTheory.CompanionTheory.ThetaBound
