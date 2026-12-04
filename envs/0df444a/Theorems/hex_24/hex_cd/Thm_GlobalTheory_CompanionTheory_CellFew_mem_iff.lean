-- Prove2me | Theorems.hex_24.hex_cd.Thm_GlobalTheory_CompanionTheory_CellFew_mem_iff
-- name    : GlobalTheory.CompanionTheory.CellFew.mem_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:01:01.393606+00:00
-- url     : https://prove2.me/theorems/24cdab72-5038-5516-92f2-17e5d4f9dd3b
-- title:
--   Cell Few: mem iff
-- statement:
--   The Cell Few construction uses the mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixEqBlockDecomposition.lean#L175-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixEqBlockDecomposition.lean#L175-L193

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_2b.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixEqBlockDecomposition
import Theorems.hex_ec.hex_22.Thm_GlobalTheory_UnitarySplit_mem_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Cell
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellFew
variable {D : D7} {p : ℕ}

theorem GlobalTheory.CompanionTheory.CellFew.mem_iff (nb : hermA D p → G D p) (hnb : IsNMap nb) (w : G D p) (hw : IsW w) (e : AE D) (he2 : e * e = e)
    (hce : cA D e = e) {m : ℕ} {Ω : Fin m → Type} [∀ i, Field (Ω i)] (φ : ∀ i, AE D →+* Ω i) (hφe : ∀ i, φ i e = 1)
    (hcrit : ∀ z : AE D, IsUnit (1 - e + e * z) ↔ ∀ i, φ i z ≠ 0) (Y : Mx D p p) (hY : adj Y = Y)
    (x : G D p) (s : AE D) (hs : cA D s = s) :
    x * (w * nb (lineS e he2 hce Y hY s hs).1 * w⁻¹) ∈ cell e ↔
      ∀ i, Matrix.det ((φ i).mapMatrix (cB x) - φ i s • (φ i).mapMatrix (dB x * Y)) ≠ 0 := by sorry
