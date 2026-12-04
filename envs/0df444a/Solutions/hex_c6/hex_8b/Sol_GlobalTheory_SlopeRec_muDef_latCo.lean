-- Prove2me | solution 1 for GlobalTheory.SlopeRec.muDef_latCo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:28:07.721568+00:00
-- url     : https://prove2.me/submissions/56b58910-bdda-4c41-bcc5-588ef0c13c55

import Mathlib
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_2f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ValuationFormPsiBalancedSymmetricPeriodForm
import Definitions.hex_23.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_TowerOfAt
import Definitions.hex_e3.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonnegOfMemCStarSet
import Theorems.hex_12.hex_b6.Thm_GlobalTheory_SlopeRec_zl_latCo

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
open GlobalTheory GlobalTheory.SlopeRec
open NumberField IsDedekindDomain Module GlobalTheory.AllWt GlobalTheory.CompHt Formalism.HN Formalism.HermitianLatticesTheory
open scoped ENNReal
variable {K V W : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable (N : (K →+* ℂ) → V → ℝ) (N' : (K →+* ℂ) → W → ℝ)
variable {N N'}
variable [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
variable [StarRing K]
namespace GlobalTheory.SlopeRec
theorem _root_.solution (h : HasGram N) {L : Submodule (𝓞 K) V} (hL : L.FG) :
    muDef (Pi.basisFun K (Fin (cDim N))) (frameCo N) (latCo N L) = slope_sq N L := by
  obtain ⟨b, hb, h1, -⟩ := exists_basis_co h
  rw [slope_sq_eq hb hL, muDef, muDef, Formalism.HN.slope, Formalism.HN.slope, zl_latCo h1]
end GlobalTheory.SlopeRec
