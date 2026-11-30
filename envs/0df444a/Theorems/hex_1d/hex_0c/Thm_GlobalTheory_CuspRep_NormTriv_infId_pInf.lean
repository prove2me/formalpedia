-- Prove2me | Theorems.hex_1d.hex_0c.Thm_GlobalTheory_CuspRep_NormTriv_infId_pInf
-- name    : GlobalTheory.CuspRep.NormTriv.infId_pInf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:09:13.10655+00:00
-- url     : https://prove2.me/theorems/1d0cb6c2-3761-418f-baf9-805266f4a330
-- title:
--   Norm Triv: inf Id p Inf
-- statement:
--   The Norm Triv construction uses the inf Id p Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsCsdOfCharOfRes.lean#L73-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsCsdOfCharOfRes.lean#L73-L87

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_ab.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCsdOfCharOfRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.Mem.Chr
open GlobalTheory.FrobDense
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.NormTriv
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.CuspRep.NormTriv.infId_pInf [IsTotallyComplex L] (k : Lˣ) :
    infId L (Units.map (pInf L).toMonoidHom (diagUnits L k)) = ∏ w, infIdele L w (atInf w k) := by sorry
