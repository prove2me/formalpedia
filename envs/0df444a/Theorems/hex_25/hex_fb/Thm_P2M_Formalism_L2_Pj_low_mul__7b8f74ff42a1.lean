-- Prove2me | Theorems.hex_25.hex_fb.Thm_P2M_Formalism_L2_Pj_low_mul__7b8f74ff42a1
-- name    : P2M_Formalism_L2_Pj_low_mul__7b8f74ff42a1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:56:30.547774+00:00
-- url     : https://prove2.me/theorems/25fb2889-93a6-536e-b380-4691afb6cc25
-- title:
--   P2 M Formalism L2 Pj low mul  7b8f74ff42a1: P2 M Formalism L2 Pj low mul  7b8f74ff42a1
-- statement:
--   The P2 M Formalism L2 Pj low mul  7b8f74ff42a1 construction uses the P2 M Formalism L2 Pj low mul  7b8f74ff42a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftRG.lean#L77-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftRG.lean#L77-L88

import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Definitions.hex_31.hex_6e.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftRG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset
variable {Λ : Type*} [CommRing Λ] {σ : Type*} [DecidableEq σ] (hd : (σ →₀ ℕ) → Λ →+ Λ)
variable {hd}

theorem P2M_Formalism_L2_Pj_low_mul__7b8f74ff42a1 (hdm : ∀ β x z, hd β (x * z) = ∑ q ∈ antidiagonal β, hd q.1 x * hd q.2 z) (I : Ideal Λ)
    {n m : ℕ} {z z' : Λ} (hz : ∀ β, hd β z ∈ I ^ (n - Finsupp.degree β))
    (hz' : ∀ β, hd β z' ∈ I ^ (m - Finsupp.degree β)) (β : σ →₀ ℕ) :
    hd β (z * z') ∈ I ^ (n + m - Finsupp.degree β) := by sorry

alias «Formalism».«L2».«Pj».«low_mul'» := P2M_Formalism_L2_Pj_low_mul__7b8f74ff42a1
