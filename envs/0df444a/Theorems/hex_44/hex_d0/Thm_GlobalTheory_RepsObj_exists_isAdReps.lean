-- Prove2me | Theorems.hex_44.hex_d0.Thm_GlobalTheory_RepsObj_exists_isAdReps
-- name    : GlobalTheory.RepsObj.exists_isAdReps
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:46:07.698429+00:00
-- url     : https://prove2.me/theorems/44d0c511-4351-5b07-889d-990d5013cb9b
-- title:
--   Reps Obj: exists is Ad Reps
-- statement:
--   The Reps Obj construction uses the exists is Ad Reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRepsOfOpenCompact.lean#L129-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRepsOfOpenCompact.lean#L129-L146

import Mathlib
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfFiniteIndex
import Definitions.hex_ca.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SplitOffBadOfSuppSplitOff
import Definitions.hex_c1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardFrameOfDiagonalStages
import Definitions.hex_e1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TendstoSmulZeroOfCompact
import Definitions.hex_d6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfOrderDvd
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_8f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfOpenCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open scoped TensorProduct Matrix ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RepsObj
open GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting hiding levJ
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.DIV
variable {D : D7} {T : Type} (L : LevCh D T) (i : Fin D.R.m) (t : T)

theorem GlobalTheory.RepsObj.exists_isAdReps (hβ : IsSDFrame (Vc D i) (L.βV i) (L.ΛV i) 1) (hp : (Vc D i).IsPosDef) {bad : ℕ} (hb : IsBad L t bad)
    {M : ℕ} (hM : 0 < M) : ∃ (n : ℕ) (h : Fin n → GA D (Vc D i)) (gam : Fin n → ℕ),
      IsSubLev (Vc D i) (GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting.levJ L i t) (GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting.levJ L i t) 1 ∧
      IsAdReps (Vc D i) (L.ΛV i) (GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting.levJ L i t) bad (fun a => fin _ (h a))
        (fun a => Bridge.hLat (Vc D i) (fin _ (h a))) gam ∧
      IsLatReps (Vc D i) (L.ΛV i) bad (fun a => Bridge.hLat (Vc D i) (fin _ (h a))) ∧
      ∀ a, GlobalTheory.UnRep.SuppSplit (GlobalTheory.Member.cF D) (bad * M) (finHom (Vc D i) (h a)).1 := by sorry
