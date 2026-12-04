-- Prove2me | Theorems.hex_1e.hex_ec.Thm_P2M_GlobalTheory_WhitTorus_val_emb__tD_one_37cfab216143
-- name    : P2M_GlobalTheory_WhitTorus_val_emb__tD_one_37cfab216143
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:03:34.028957+00:00
-- url     : https://prove2.me/theorems/1eec51b3-6527-5a73-8188-1c947e60eac0
-- title:
--   P2 M Global Theory Whit Torus val emb  t D one 37cfab216143: P2 M Global Theory Whit Torus val emb  t D one 37cfab216143
-- statement:
--   The P2 M Global Theory Whit Torus val emb  t D one 37cfab216143 construction uses the P2 M Global Theory Whit Torus val emb  t D one 37cfab216143 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfNotAntitoneInt.lean#L130-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfNotAntitoneInt.lean#L130-L140

import Mathlib
import Definitions.hex_89.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_HasGammaX
import Definitions.hex_cc.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniFormula
import Definitions.hex_e8.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MultisetProdMapProductEqProdProd
import Definitions.hex_a8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IwasawaCellDecomposition
import Definitions.hex_73.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCellOfUnipotentIwahoriProduct
import Definitions.hex_75.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicIwasawaCellsDisjointOffFinset
import Definitions.hex_16.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDEqSumOfAgree
import Definitions.hex_42.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfNotAntitoneInt
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix MeasureTheory
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.WhitTorus

theorem P2M_GlobalTheory_WhitTorus_val_emb__tD_one_37cfab216143 (K : Type) [Field K] {m j n : ℕ} (hn : m + (j + 1) = n) (ϖ : Kˣ) (a : Fin m → ℤ) :
    ((emb₂ K (stdSum hn) (GlobalTheory.IwaCell.tD ϖ a, 1) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      Matrix.diagonal fun k : Fin n => ((ϖ ^ (if h : (k : ℕ) < m then a ⟨k, h⟩ else 0) : Kˣ) : K) := by sorry

alias «GlobalTheory».«WhitTorus».«val_emb₂_tD_one» := P2M_GlobalTheory_WhitTorus_val_emb__tD_one_37cfab216143
