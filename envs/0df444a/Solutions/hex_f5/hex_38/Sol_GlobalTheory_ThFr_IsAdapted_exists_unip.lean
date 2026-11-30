-- Prove2me | solution 1 for GlobalTheory.ThFr.IsAdapted.exists_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:21:41.947478+00:00
-- url     : https://prove2.me/submissions/5d89cf35-287d-46ad-9c43-103e1daf59d0

import Mathlib
import Definitions.hex_a6.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowCoefficientBounds
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MatRmulUnipMulHeadProj
import Definitions.hex_b7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsSymplecticCoordinatesAdapted
import Definitions.hex_d3.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsHarmonicAndMemMinorSpan
import Theorems.hex_bc.hex_c6.Thm_GlobalTheory_ThFr_exists_unip_coper_eq_zero
import Theorems.hex_72.hex_5e.Thm_GlobalTheory_ThFr_IsAdapted_part_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
variable {q0 : ℕ} (hr : X.p0 + q0 = r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ)
  (idx : Fin g ≃ X.Ψ × Fin r)
variable {X bas} (hs : IsSympl X bas)
include hs
variable {ξ : Fin r → E} {S : Finset (Fin g)} (hA : IsAdapted X bas ξ S)
include hA
include idx
namespace GlobalTheory.ThFr
namespace IsAdapted
theorem _root_.solution (hξ : X.IsIso ξ) {x : Frame X.Ψ r} (hx : x ∈ X.dom) :
    ∃ K, coper X (rmul x (unip X K)) ξ = 0 :=
  exists_unip_coper_eq_zero hξ.2.1 (fun τ => (hx τ).1)
    (fun τ => (hA.part_ne_zero hs idx hξ hx τ).1) fun τ => (hA.part_ne_zero hs idx hξ hx τ).2
end IsAdapted
end GlobalTheory.ThFr
