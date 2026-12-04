-- Prove2me | Theorems.hex_1e.hex_c8.Thm_GlobalTheory_CompanionTheory_GE_Family_exists_X_pow_mul_mem
-- name    : GlobalTheory.CompanionTheory.GE.Family.exists_X_pow_mul_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:11:43.008264+00:00
-- url     : https://prove2.me/theorems/1ec823aa-e6fc-53d9-979d-378ef4960bf8
-- title:
--   Family: exists X pow mul mem
-- statement:
--   The Family construction uses the exists X pow mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThickeningVanishingIdealSystem.lean#L96-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThickeningVanishingIdealSystem.lean#L96-L135

import Mathlib
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_dd.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemVanishingIdealIffKillsForm
import Definitions.hex_7a.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartVanishingKillsFormMulPow
import Definitions.hex_85.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedImmersionPullbackKernelSup
import Definitions.hex_25.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningSectionHomogeneousForm
import Definitions.hex_1b.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningVanishingIdealSystem
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
open GlobalTheory.ProjSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Family
variable {R : Type} [CommRing R] {N : ℕ}

theorem GlobalTheory.CompanionTheory.GE.Family.exists_X_pow_mul_mem {Y Z : Scheme.{0}} (φ : Y ⟶ PSpace R N) [QuasiCompact φ]
    (ψ : Z ⟶ PSpace R N) [QuasiCompact ψ] (I : Ideal R) (e : ℕ)
    (hker : Scheme.Hom.ker ψ = Scheme.Hom.ker φ ⊔ Scheme.Hom.ker (thickι R I N e))
    {n : ℕ} {f : MvPolynomial (Fin (N + 1)) R} {hf : f.IsHomogeneous n}
    (hK : KillsForm ψ n f hf) (k : Fin (N + 1)) :
    ∃ m : ℕ, X k ^ m * f ∈ vanIdeal φ ⊔
      (I ^ (e + 1)).map (C : R →+* MvPolynomial (Fin (N + 1)) R) := by sorry
