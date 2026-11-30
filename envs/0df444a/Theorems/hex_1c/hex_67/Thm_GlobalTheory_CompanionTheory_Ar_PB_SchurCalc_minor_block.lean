-- Prove2me | Theorems.hex_1c.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_PB_SchurCalc_minor_block
-- name    : GlobalTheory.CompanionTheory.Ar.PB.SchurCalc.minor_block
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:56:23.732937+00:00
-- url     : https://prove2.me/theorems/1c677553-2d2a-5e87-91f5-513e00c1907c
-- title:
--   Schur Calc: minor block
-- statement:
--   The Schur Calc construction uses the minor block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MinorIJEqSubmatrix.lean#L139-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MinorIJEqSubmatrix.lean#L139-L190

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_f9.hex_45.Def_ReciprocityTheory_SemistableReduction_SemiContractA
import Definitions.hex_c2.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJEqSubmatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.SchurCalc
variable {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.SchurCalc.minor_block (H U U' : Matrix (Fin N) (Fin N) ℂ) (C : Finset (Fin N)) (ca cb : Fin N) {m : ℕ}
    (hA : IsUnit (H.submatrix (C.orderEmbOfFin rfl) (C.orderEmbOfFin rfl)).det)
    (c c' : Fin m → Fin N) (I J : Finset (Fin N)) (hI : I.card = C.card + m) (hJ : J.card = C.card + m)
    (hCI : ∀ x ∈ C, x ∈ I) (hCJ : ∀ x ∈ C, x ∈ J) (hcI : ∀ y, c y ∈ I) (hcJ : ∀ y, c' y ∈ J)
    (sc : StrictMono c) (sc' : StrictMono c') (hc : ∀ x ∈ C, ∀ y, x < c y) (hc' : ∀ x ∈ C, ∀ y, x < c' y)
    (w w' : Matrix (Fin 2) (Fin m) ℂ)
    (hUe : ∀ x ∈ C, ∀ l, U l x = if l = x then 1 else 0) (hUe' : ∀ x ∈ C, ∀ l, U' l x = if l = x then 1 else 0)
    (hUc : ∀ y l, U l (c y) = (if l = ca then w 0 y else 0) + if l = cb then w 1 y else 0)
    (hUc' : ∀ y l, U' l (c' y) = (if l = ca then w' 0 y else 0) + if l = cb then w' 1 y else 0) :
    minorIJ (Uᴴ * H * U') I J =
      (H.submatrix (C.orderEmbOfFin rfl) (C.orderEmbOfFin rfl)).det * (wᴴ * schurPlane H C ca cb * w').det := by sorry
