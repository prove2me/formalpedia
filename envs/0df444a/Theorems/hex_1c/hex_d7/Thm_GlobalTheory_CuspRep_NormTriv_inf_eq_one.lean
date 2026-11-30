-- Prove2me | Theorems.hex_1c.hex_d7.Thm_GlobalTheory_CuspRep_NormTriv_inf_eq_one
-- name    : GlobalTheory.CuspRep.NormTriv.inf_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:38:32.303225+00:00
-- url     : https://prove2.me/theorems/1cd7659c-dff8-5645-854b-6dab76dec0e0
-- title:
--   Norm Triv: inf eq one
-- statement:
--   The Norm Triv construction uses the inf eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsCsdOfCharOfRes.lean#L136-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsCsdOfCharOfRes.lean#L136-L166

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
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation "𝐅" => maximalRealSubfield L
local notation "𝐜" => AlgEquiv.toRingEquiv (IsCMField.complexConj L)

theorem GlobalTheory.CuspRep.NormTriv.inf_eq_one (χ : HChar L) (h : ∀ (k : Lˣ) (t : (𝐅)ˣ), upF 𝐅 t = k * cU 𝐜 k → ∀ w, χ.resInf w t = 1)
    (u : (Cinf L)ˣ) : chiInf χ (u * Units.map (starRingEnd (Cinf L)).toMonoidHom u) = 1 := by sorry
