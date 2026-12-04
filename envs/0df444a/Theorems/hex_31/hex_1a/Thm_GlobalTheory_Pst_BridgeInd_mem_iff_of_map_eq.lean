-- Prove2me | Theorems.hex_31.hex_1a.Thm_GlobalTheory_Pst_BridgeInd_mem_iff_of_map_eq
-- name    : GlobalTheory.Pst.BridgeInd.mem_iff_of_map_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:30:57.406142+00:00
-- url     : https://prove2.me/theorems/311ab48a-91e8-53cb-8b10-d1c652fbb342
-- title:
--   Bridge Ind: mem iff of map eq
-- statement:
--   The Bridge Ind construction uses the mem iff of map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalIndepBridge.lean#L103-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalIndepBridge.lean#L103-L110

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_40.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIndepBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory.Pst Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.Pst
open GlobalTheory.Pst.BridgeInd
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)

theorem GlobalTheory.Pst.BridgeInd.mem_iff_of_map_eq {S S' : IntermediateField ℚ_[l] (Om l)} {g : GQ l}
    (e : S' = S.map (g : Om l →ₐ[ℚ_[l]] Om l)) (x : Om l) : x ∈ S ↔ g x ∈ S' := by sorry
