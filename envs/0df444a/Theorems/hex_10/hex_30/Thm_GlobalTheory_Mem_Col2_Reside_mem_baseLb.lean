-- Prove2me | Theorems.hex_10.hex_30.Thm_GlobalTheory_Mem_Col2_Reside_mem_baseLb
-- name    : GlobalTheory.Mem.Col2.Reside.mem_baseLb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T11:19:31.67648+00:00
-- url     : https://prove2.me/theorems/103045b3-43b4-536c-8108-23c751d33498
-- title:
--   Reside: mem base Lb
-- statement:
--   The Reside construction uses the mem base Lb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InclMulInvMul.lean#L401-L414
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InclMulInvMul.lean#L401-L414

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_77.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FunKilled
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_95.hex_93.Def_Formalism_LocalToGlobal_Columns_LevPackFrLat
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.Reside

theorem GlobalTheory.Mem.Col2.Reside.mem_baseLb {B : Base} {X : PreX B.toPre} (hPr : (B.primes X).Ok) (u : B.Word) (n : ℕ) [NeZero n] (x : Fin n → B.host.E) :
    x ∈ baseLb B.fields.E n ((B.primes X).vT u) ↔ x ∈ baseL B n (X.piT u) := by sorry
