-- Prove2me | Theorems.hex_02.hex_bf.Thm_GlobalTheory_RedFun_frame_transport_semi
-- name    : GlobalTheory.RedFun.frame_transport_semi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:34:26.694529+00:00
-- url     : https://prove2.me/theorems/02bf3abf-ecd1-58aa-9c0f-df580cf4ceca
-- title:
--   Red Fun: frame transport semi
-- statement:
--   The Red Fun construction uses the frame transport semi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsExactFunctorPhiGammaOfFrames.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsExactFunctorPhiGammaOfFrames.lean#L29-L36

import Mathlib
import Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
import Definitions.hex_5e.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExactFunctorPhiGammaOfFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RedFun
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present GlobalTheory.RedFun Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
variable {k : Type} [Field k] {Rk : Type} [CommRing Rk] [Algebra k Rk] {κ : k⸨X⸩ →+* Rk}

theorem GlobalTheory.RedFun.frame_transport_semi {ε ε' : Rk} {m m' : ℕ} {β : Vc k m →+ Rk ⊗[k] (Fin m → k)}
    {β' : Vc k m' →+ Rk ⊗[k] (Fin m' → k)} (h : IsFrame κ ε β) (h' : IsFrame κ ε' β')
    (T : Rk ⊗[k] (Fin m → k) →ₗ[k] Rk ⊗[k] (Fin m' → k)) (s : k⸨X⸩ →ₐ[k] k⸨X⸩)
    (hT : ∀ c y, T (κ c • y) = κ (s c) • T y) (hst : ∀ x, ∃ y, β' y = T (β x)) :
    ∃ u : Vc k m →ₗ[k] Vc k m', (∀ x, β' (u x) = T (β x)) ∧ Semi s u := by sorry
