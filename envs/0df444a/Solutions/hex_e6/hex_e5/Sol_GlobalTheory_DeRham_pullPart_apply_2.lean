-- Prove2me | solution 2 for GlobalTheory.DeRham.pullPart_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:33:38.242792+00:00
-- url     : https://prove2.me/submissions/228c5fca-03f4-448a-85cf-0b9e2e93f1d8

import Mathlib
import Definitions.hex_a2.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Subsingleton
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_1c.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChainComp
import Definitions.hex_cc.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimPullTensorPull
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
open scoped NumberField TensorProduct
open GlobalTheory.Cris DividedPowers
attribute [local instance] Over.cartesianMonoidalCategory
universe u
open GlobalTheory GlobalTheory.DeRham
variable {C : Type} [CommRing C] {O : Type} [Ring O]
  {B B' B'' : Over (Sp C)} [GrpObj B] [GrpObj B'] [GrpObj B'']
variable [IsCommMonObj B] [IsCommMonObj B'] [IsCommMonObj B'']
theorem solution {ρ : RingAct B O} {ρ' : RingAct B' O} {K : Type} [CommRing K] [Algebra K O]
    (χ : K →+* C) (ε : C ⊗[ℤ] O) (u : B' ⟶ B) (hu : GlobalTheory.IwLevel.IsLin ρ' ρ u) (h : epsPart ρ χ ε) :
    haveI := hu.hom
    (pullPart χ ε u hu h : primDR B') = primPull (dp0 C) (𝟙 _) u h := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold primDR; try unfold primPull; try unfold dp0; first | rfl | simp_all | ring | omega | grind | aesop)
