-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Moeb.posDef_transpose_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T17:34:52.084913+00:00
-- url     : https://prove2.me/submissions/8b82d899-4d11-4512-83f1-208413d2fe73

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_85.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallAutomorphismInverseExists
import Definitions.hex_8e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PosSemidefOfIntQuadNonneg
import Definitions.hex_20.hex_73.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallMobiusHolomorphicPotentialChange
import Theorems.hex_94.hex_d2.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Moeb_posDef_one_sub_swap
import Theorems.hex_64.hex_ed.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Moeb_transpose_one_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Moeb
variable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Moeb
theorem _root_.solution (Z : Matrix a b ℂ) :
    (1 - Zᴴ * Z).PosDef ↔ (1 - (Zᵀ)ᴴ * Zᵀ).PosDef := by
  constructor
  · intro h
    have h1 := h.transpose
    rw [transpose_one_sub] at h1
    have h2 := posDef_one_sub_swap (Zᵀ)ᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact h1)
    rwa [Matrix.conjTranspose_conjTranspose] at h2
  · intro h
    have h2 := posDef_one_sub_swap Zᵀ h
    rw [← transpose_one_sub] at h2
    have h1 := h2.transpose
    rwa [Matrix.transpose_transpose] at h1
end GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Moeb
