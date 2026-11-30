-- Prove2me | Theorems.hex_48.hex_71.Thm_GlobalTheory_CuspRep_LocUniq_equiv_of_iSup_range
-- name    : GlobalTheory.CuspRep.LocUniq.equiv_of_iSup_range
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:08:31.666778+00:00
-- url     : https://prove2.me/theorems/48712da6-14cd-5f8b-8571-d8eea7a35b61
-- title:
--   Loc Uniq: equiv of i Sup range
-- statement:
--   The Loc Uniq construction uses the equiv of i Sup range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EquivOfISupRange.lean#L8-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EquivOfISupRange.lean#L8-L22

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep Matrix
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.LocUniq

theorem GlobalTheory.CuspRep.LocUniq.equiv_of_iSup_range {R M S S' : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup S] [Module R S]
    [AddCommGroup S'] [Module R S'] [IsSimpleModule R S] [IsSimpleModule R S']
    (h : ∀ x : M, x ∈ ⨆ f : S →ₗ[R] M, LinearMap.range f) (g : S' →ₗ[R] M) (hg : Function.Injective g) :
    Nonempty (S ≃ₗ[R] S') := by sorry
