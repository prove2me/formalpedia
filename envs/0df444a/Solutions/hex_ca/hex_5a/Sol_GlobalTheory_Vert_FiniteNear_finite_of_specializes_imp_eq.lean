-- Prove2me | solution 1 for GlobalTheory.Vert.FiniteNear.finite_of_specializes_imp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:46:09.069663+00:00
-- url     : https://prove2.me/submissions/0bfeb6e9-2177-42da-bee0-f1580c09aafd

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_97.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicOfFiniteTypeOfComapEqBot
import Definitions.hex_dd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLeHeightComapFiniteTypeStatement
import Definitions.hex_16.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineFiniteCoverRelDimZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.Twist
open TopologicalSpace
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.FiniteNear
namespace GlobalTheory.Vert.FiniteNear
theorem _root_.solution {X : Type} [TopologicalSpace X] [NoetherianSpace X] [QuasiSober X]
    (h : ∀ x y : X, x ⤳ y → x = y) : Finite X := by
  have : T1Space X := t1Space_iff_specializes_imp_eq.2 h
  have hfin := NoetherianSpace.finite_irreducibleComponents (α := X)
  have hZ : ∀ Z ∈ irreducibleComponents X, Z.Finite := fun Z hZ => by
    obtain ⟨x, hx⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
    rw [← hx.def, closure_singleton]
    exact Set.finite_singleton x
  have hu : (Set.univ : Set X) ⊆ ⋃ Z ∈ irreducibleComponents X, Z := fun x _ =>
    Set.mem_biUnion (irreducibleComponent_mem_irreducibleComponents x) (mem_irreducibleComponent)
  exact Set.finite_univ_iff.1 ((hfin.biUnion hZ).subset hu)
end GlobalTheory.Vert.FiniteNear
