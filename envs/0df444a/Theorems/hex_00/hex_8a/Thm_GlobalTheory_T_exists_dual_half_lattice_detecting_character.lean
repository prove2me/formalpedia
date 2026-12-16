-- Prove2me | Theorems.hex_00.hex_8a.Thm_GlobalTheory_T_exists_dual_half_lattice_detecting_character
-- name    : GlobalTheory.T.exists_dual_half_lattice_detecting_character
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:08:01.87158+00:00
-- url     : https://prove2.me/theorems/008a3d58-39f0-5fd2-aaac-64da45103b36
-- title:
--   T: exists dual half lattice detecting character
-- statement:
--   The T construction uses the exists dual half lattice detecting character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsDualHalfLatticeDetectingCharacterStatement.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsDualHalfLatticeDetectingCharacterStatement.lean#L19-L25

import Mathlib
import Definitions.hex_e4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDualHalfLatticeDetectingCharacter
import Mathlib
import Definitions.hex_b9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SuppInd
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_e6.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HalfLinearCocycle
import Definitions.hex_c1.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LocalIntegralGL
import Definitions.hex_9e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDualHalfLatticeDetectingCharacterStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar
open Formalism.L2.DIV (kP Pl LevelP)
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_dual_half_lattice_detecting_character : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting.PlaceModels D → ∀ i t σ s P cμ cη m ω BW f₀ f c io, GlobalTheory.LiftRows.IsLiftDataC R F i t σ s P cμ cη m ω BW f₀ f c io → ∀ e : AE D, IsIdemSum e (R.Pg ∪ R.Q t) → ∀ x : WO (Vc D i) (Wc D i), IsHalf (cA D e) x → IsIntM (frMapAdj (Vc D i) (Wc D i) (R.βV i) (R.βW i) x) →
  (∃ PP ∈ R.Pg ∪ R.Q t, redM PP (frMapAdj (Vc D i) (Wc D i) (R.βV i) (R.βW i) x) ≠ 0) →
  ∃ y : WO (Vc D i) (Wc D i), IsHalf (cA D (cA D e)) y ∧
    (∀ k : WO (Vc D i) (Wc D i), IsHalf (cA D e) k → IsIntM (frMapAdj (Vc D i) (Wc D i) (R.βV i) (R.βW i) k) → (∀ PP ∈ R.Pg ∪ R.Q t, redM PP (frMapAdj (Vc D i) (Wc D i) (R.βV i) (R.βW i) k) = 0) →
      R.ψ (symplO (Vc D i) (Wc D i) k y) = 1) ∧
    R.ψ (symplO (Vc D i) (Wc D i) x y) ≠ 1 := by sorry
