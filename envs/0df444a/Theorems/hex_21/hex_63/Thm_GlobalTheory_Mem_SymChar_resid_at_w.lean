-- Prove2me | Theorems.hex_21.hex_63.Thm_GlobalTheory_Mem_SymChar_resid_at_w
-- name    : GlobalTheory.Mem.SymChar.resid_at_w
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:27:23.108196+00:00
-- url     : https://prove2.me/theorems/2163d645-d471-5ac4-af5b-d194305a8d26
-- title:
--   Sym Char: resid at w
-- statement:
--   The Sym Char construction uses the resid at w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeArgumentResidueEqWeightedSymmetricFrameSum.lean#L17-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeArgumentResidueEqWeightedSymmetricFrameSum.lean#L17-L96

import Mathlib
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneSubEwMem
import Definitions.hex_b6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagDualVectorPairingSymmetricFrameModPlaceStatement
import Definitions.hex_f6.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnipotentDualVectorPairingSymmetricFrameModPlaceStatement
import Definitions.hex_94.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMemPlaceIdealSpanOfNeOneStatement
import Definitions.hex_49.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricFrameWeightedEdgeSumReindexStatement
import Definitions.hex_4a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeArgumentResidueEqWeightedSymmetricFrameSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SymChar
open GlobalTheory.Mem.SymChar.Resid

theorem GlobalTheory.Mem.SymChar.resid_at_w : ∀ (D : D7) (X : HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D), (∀ x : X.B.I.E, HEq (X.ιE x) x) → (∀ kv : (Σ k : Fin 2, D.nd.PlG k), ((D.host.g kv.1 : ℕ) : 𝓞 D.host.E) ∈ (D.naut.plGw kv.1 kv.2).asIdeal) → ∀ (kv : Σ k : Fin 2, D.nd.PlG k), ∀ k ∈ X.B.I.Kset, ∀ N : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1)), GlobalTheory.Mem.SymFrame.IsMatIn X (D.naut.plGw kv.1 kv.2) (GlobalTheory.Mem.SymFrame.symVec X (D.naut.plGw kv.1 kv.2)) k N → GlobalTheory.Mem.SymChar.ModW X (D.naut.plGw kv.1 kv.2) (GlobalTheory.Mem.SymChar.argS X k) (∑ i, ∑ j, if symEdge D.R.rS D.R.k i j then ((GlobalTheory.Mem.SymChar.wtA D.R.rS D.R.k (GlobalTheory.Mem.SymChar.side X (D.naut.plGw kv.1 kv.2)) i j : ℤ) : ZMod (D.host.g kv.1)) * N i j else 0) := by sorry
