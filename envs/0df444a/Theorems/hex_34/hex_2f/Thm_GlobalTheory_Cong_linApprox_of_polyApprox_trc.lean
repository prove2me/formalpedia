-- Prove2me | Theorems.hex_34.hex_2f.Thm_GlobalTheory_Cong_linApprox_of_polyApprox_trc
-- name    : GlobalTheory.Cong.linApprox_of_polyApprox_trc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:33:17.815196+00:00
-- url     : https://prove2.me/theorems/342fe1a5-f0f2-4437-af2c-9efc562d2aae
-- title:
--   Cong: lin Approx of poly Approx trc
-- statement:
--   The Cong construction uses the lin Approx of poly Approx trc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinApproxOfPolyApproxTrc.lean#L8-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinApproxOfPolyApproxTrc.lean#L8-L28

import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_2c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteSemisimple
import Definitions.hex_ae.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinApproxOfPolyApproxTrc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N GlobalTheory.Cong GlobalTheory.PsChar
open GlobalTheory GlobalTheory.Cong

theorem GlobalTheory.Cong.linApprox_of_polyApprox_trc : ∀ (k Γ : Type) [NormedField k] [IsUltrametricDist k] [Group Γ] (a : ℕ)
    (r : Γ →* GL (Fin a) k) (C : Set (Γ →* GL (Fin a) k)), PolyApprox (trc r) (trc '' C) → LinApprox r C := by sorry
