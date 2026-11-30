-- Prove2me | Theorems.hex_25.hex_92.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_proj_eq_of_segre_5e731bf6115c
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_proj_eq_of_segre_5e731bf6115c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:08:46.073139+00:00
-- url     : https://prove2.me/theorems/2592eef2-6468-5ce1-8d62-c1cef4d69760
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Model Fibre Sum Almost Everywhere proj eq of segre 5e731bf6115c: P2 M Ground Theory Heights  Heights Lower Bound Free Model Fibre Sum Almost Everyw
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Model Fibre Sum Almost Everywhere proj eq of segre 5e731bf6115c construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Model Fibre Sum Almost Everywhere proj eq of segre 5e731bf6115c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PModelFibreSumAeFibres.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PModelFibreSumAeFibres.lean#L30-L34

import Mathlib
import Definitions.hex_62.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelFibreSumAe
import Definitions.hex_cb.hex_ff.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeF
import Definitions.hex_4f.hex_2b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeG
import Definitions.hex_15.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PModelFibreSumAeFibres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.LowerBoundFree.ModelFibreSumAlmostEverywhere
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} {e : ℕ}
  (M : CxModel P e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_proj_eq_of_segre_5e731bf6115c {x : M.Xc} {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts P) (μ : ℂ) (hμ : μ ≠ 0)
    (h : segre z = μ • segre (modelLift M x x)) : M.proj z = x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«ModelFibreSumAlmostEverywhere».«proj_eq_of_segre» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_proj_eq_of_segre_5e731bf6115c
