-- Prove2me | Theorems.hex_1a.hex_82.Thm_PositivityTheory_SiegelWeilFormula_Ald_unitary_conj_iff
-- name    : PositivityTheory.SiegelWeilFormula.Ald.unitary_conj_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:30:18.45649+00:00
-- url     : https://prove2.me/theorems/1a82e619-d70b-5661-bc1e-e5f6bdd8193b
-- title:
--   Ald: unitary conj iff
-- statement:
--   The Ald construction uses the unitary conj iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/UnitaryConjIff.lean#L12-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/UnitaryConjIff.lean#L12-L39

import Definitions.hex_5a.hex_07.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_LdExOfLeaves
import Definitions.hex_b6.hex_71.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_BlockIndexInrLast
import Definitions.hex_7d.hex_98.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_UnitaryConjIff
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald

theorem PositivityTheory.SiegelWeilFormula.Ald.unitary_conj_iff {S ι : Type*} [CommRing S] [Fintype ι] [DecidableEq ι] (c : S →+* S) (D J P Q X : Matrix ι ι S)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hG : Pᵀ * D * P.map c = J) :
    Xᵀ * D * X.map c = D ↔ (Q * X * P)ᵀ * J * (Q * X * P).map c = J := by sorry
