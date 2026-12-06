-- Prove2me | Theorems.hex_29.hex_4a.Thm_GlobalTheory_AtTypeClosed_exists_closed_ok
-- name    : GlobalTheory.AtTypeClosed.exists_closed_ok
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:55:05.285229+00:00
-- url     : https://prove2.me/theorems/294a75c7-e483-5e74-ae9d-6da20e6c077b
-- title:
--   At Type Closed: exists closed ok
-- statement:
--   The At Type Closed construction uses the exists closed ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RanksFourToFrame.lean#L115-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RanksFourToFrame.lean#L115-L144

import Mathlib
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_0a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAtTypeAndOrd
import Definitions.hex_70.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RanksFourToFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.AtTypeClosed
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
open Formalism.L2.Host

theorem GlobalTheory.AtTypeClosed.exists_closed_ok : ∃ (X : Fields) (Pr : Primes X) (R : Ranks) (Ch : Chars X Pr R.m)
    (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S₀ : Set ℕ) (mu : Tup X.F X.E X.K S₀)
    (cst : LocCst X (rowSG Pr sel mu)) (σ₀ : X.K →+* ℂ) (P : rowSG Pr sel mu) (k : Type) (_ : Field k) (_ : ValuativeRel k)
    (_ : TopologicalSpace k) (_ : IsNonarchimedeanLocalField k) (ι : X.E →+* k) (s : ℕ) (S : SymData k s R.k),
    X.Ok ∧ Pr.Ok ∧ Ch.Ok ∧ X.f = R.f ∧ chiP Ch P.1 0 ≠ 1 ∧ 4 ≤ R.m ∧ AtType Ch sel mu cst σ₀ P ι S := by sorry
