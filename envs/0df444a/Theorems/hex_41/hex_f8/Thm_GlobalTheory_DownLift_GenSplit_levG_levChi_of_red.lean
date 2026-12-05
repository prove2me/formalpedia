-- Prove2me | Theorems.hex_41.hex_f8.Thm_GlobalTheory_DownLift_GenSplit_levG_levChi_of_red
-- name    : GlobalTheory.DownLift.GenSplit.levG_levChi_of_red
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T21:07:07.99627+00:00
-- url     : https://prove2.me/theorems/41f8c60a-0a71-5b90-8f69-9c7f2902092d
-- title:
--   Gen Split: lev G lev Chi of red
-- statement:
--   The Gen Split construction uses the lev G lev Chi of red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchrodingerFunctionInvariantTypePrime.lean#L49-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchrodingerFunctionInvariantTypePrime.lean#L49-L123

import Mathlib
import Definitions.hex_2a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankWeightComponentEq
import Definitions.hex_ce.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEqZeroOfReal
import Definitions.hex_d7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceAdjointMatrixIsCoordinateEquivariant
import Definitions.hex_12.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrameStatement
import Definitions.hex_ae.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetTwoDiagBlocksPropertiesStatement
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_01.hex_dc.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSumOfNoConj
import Definitions.hex_1b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchrodingerFunctionInvariantTypePrime
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (FinPl idem SplitProj IsIdemOf IsProjAt adjCo grpCo frCo)
open GlobalTheory.DownLift.GenSplit
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.GenSplit

theorem GlobalTheory.DownLift.GenSplit.levG_levChi_of_red : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), R.toLevCh.Is A.μ0 → ∀ (i : Fin D.R.m) (t : T) (PP : Pl D.host.E), PP ∈ R.Pg → ∀ (κ : GA D (Vc D i)), κ ∈ GfC (Vc D i) → finE (Vc D i) κ ∈ St (R.βV i) → ∀ (g : GL (Fin (Vc D i).rank) (kP PP)), redFn (R.βV i) PP (finE (Vc D i) κ) = g → (∀ PP', PP' ∈ R.Pg ∨ PP' ∈ R.Q t → PP' ≠ PP → redFn (R.βV i) PP' (finE (Vc D i) κ) = 1) → (∀ a b : Fin D.R.r, (g : Matrix (Fin (Vc D i).rank) (Fin (Vc D i).rank) (kP PP)) (rowIx (rank_V i) (Sum.inl a)) (rowIx (rank_V i) (Sum.inl b)) = (1 : Matrix (Fin D.R.r) (Fin D.R.r) (kP PP)) a b) → (∀ (a : Fin D.R.t) (b : Fin D.R.r), (g : Matrix (Fin (Vc D i).rank) (Fin (Vc D i).rank) (kP PP)) (rowIx (rank_V i) (Sum.inr a)) (rowIx (rank_V i) (Sum.inl b)) = 0) → κ ∈ levG (Vc D i) (R.βV i) (R.datVt i t) ∧ levChi (Vc D i) (R.βV i) (R.datVt i t) κ = ((R.chi ((i : ℕ) + 1) PP (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ)⁻¹ := by sorry
