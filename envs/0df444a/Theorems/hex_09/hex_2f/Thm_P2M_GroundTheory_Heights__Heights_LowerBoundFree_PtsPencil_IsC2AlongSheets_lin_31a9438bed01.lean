-- Prove2me | Theorems.hex_09.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_IsC2AlongSheets_lin_31a9438bed01
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_IsC2AlongSheets_lin_31a9438bed01
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:21:56.510534+00:00
-- url     : https://prove2.me/theorems/092f3429-8901-43da-b925-ab9c916e3550
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil Is C2 Along Sheets lin 31a9438bed01: P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil Is C2 Along Sheets lin 31a9438bed01
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil Is C2 Along Sheets lin 31a9438bed01 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil Is C2 Along Sheets lin 31a9438bed01 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPolyPencil.lean#L58-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPolyPencil.lean#L58-L64

import Mathlib
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_a8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPolyPencil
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
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.PtsPencil
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_IsC2AlongSheets_lin_31a9438bed01 {e : ℕ} {Q : Ideal (MRing ι)}
    {Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)} {f g : ((Σ k, ι k) → ℂ) → ℝ}
    (hf : IsC2AlongSheets Q Ψ f) (hg : IsC2AlongSheets Q Ψ g) (a b : ℝ) :
    IsC2AlongSheets Q Ψ fun z => a * f z + b * g z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«PtsPencil».«IsC2AlongSheets».«lin» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_IsC2AlongSheets_lin_31a9438bed01
