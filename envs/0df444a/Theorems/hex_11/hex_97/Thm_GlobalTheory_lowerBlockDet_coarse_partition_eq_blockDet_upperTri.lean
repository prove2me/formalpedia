-- Prove2me | Theorems.hex_11.hex_97.Thm_GlobalTheory_lowerBlockDet_coarse_partition_eq_blockDet_upperTri
-- name    : GlobalTheory.lowerBlockDet_coarse_partition_eq_blockDet_upperTri
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:50:10.83391+00:00
-- url     : https://prove2.me/theorems/11972155-9208-5fda-af2c-b2695bf3c07e
-- title:
--   Global Theory: lower Block Det coarse partition eq block Det upper Tri
-- statement:
--   The Global Theory construction uses the lower Block Det coarse partition eq block Det upper Tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SecondBlockDetEqBlockDetOfSumPartitions.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SecondBlockDetEqBlockDetOfSumPartitions.lean#L28-L35

import Mathlib
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_b9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SecondBlockDetEqBlockDetOfSumPartitions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory

theorem GlobalTheory.lowerBlockDet_coarse_partition_eq_blockDet_upperTri {κ : Type} [CommRing κ] {n r t : ℕ} (g : GL (Fin n) κ)
    (hg : g ∈ Formalism.L2.Col.blockUT n κ r [t]) :
    Formalism.L2.DIV.dBlk (fun a : Fin n => Formalism.L2.Col.coarse r [t] a.val) 1 g =
      Formalism.L2.Col.blkDet n κ (Formalism.L2.Col.coarse r [t]) 1 ⟨g, hg⟩ := by sorry
