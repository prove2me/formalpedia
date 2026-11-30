-- Prove2me | Theorems.hex_31.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_Loc_compare
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.DddTriv.Loc.compare
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:12:48.059437+00:00
-- url     : https://prove2.me/theorems/311688cb-4235-5dd5-b632-b7d3caee789f
-- title:
--   Loc: compare
-- statement:
--   The Loc construction uses the compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WedgeLineLatticeTrivialMod.lean#L396-L435
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WedgeLineLatticeTrivialMod.lean#L396-L435

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_f3.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeVectorBundleStatement
import Definitions.hex_ed.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DetFromColsFrameChange
import Definitions.hex_a0.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FromRowsMulFromColsSplit
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_d4.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeTrivialMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat Matrix
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]
variable {A B : Lat ξ E} {ϖ : Ω} {p q : ℕ} {J J' : Cpt ξ → (E →ₗ[Ω] (Fin (p + q) → Ω))}
  {x y : Cpt ξ} {v : Fin p → E} {w : Fin q → E} {T : Matrix (Fin (p + q)) (Fin q) Ω}

theorem GlobalTheory.CompanionTheory.Ar.Flat.DddTriv.Loc.compare {vy : Fin p → E} {wy : Fin q → E} {Ty : Matrix (Fin (p + q)) (Fin q) Ω}
    (hx : Loc A B ϖ J J' x v w T y) (hy : Loc A B ϖ J J' y vy wy Ty y) (h0 : ϖ ≠ 0) (hϖ : ϖ ∈ regAt ξ y)
    (hn : ¬ unitAt ξ y ϖ) :
    ∃ m n c : Ω, c ∈ regAt ξ y ∧ exteriorPower.ιMulti Ω p v = m • exteriorPower.ιMulti Ω p vy ∧
      exteriorPower.ιMulti Ω q wy = n • exteriorPower.ιMulti Ω q w ∧
      frameDet (Mat (J x) v) T - frameDet (Mat (J y) vy) Ty * m * n = ϖ * c := by sorry
