-- Prove2me | Theorems.hex_47.hex_34.Thm_Formalism_L2_KerInert_SharpPolyP_sp_wt
-- name    : Formalism.L2.KerInert.SharpPolyP.sp_wt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:27:06.147598+00:00
-- url     : https://prove2.me/theorems/4734d7db-a989-5312-b067-bb2dd853a542
-- title:
--   Sharp Poly P: sp wt
-- statement:
--   The Sharp Poly P construction uses the sp wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L347-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L347-L364

import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_a6.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SharpPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SharpPolyP
open Formalism.L2.Ker Formalism.L2.DIV Formalism.BasicNotions Formalism.L2.KerInert.SharpPolyP.Det
variable {ι : Type} [Fintype ι] {a : ℕ}

theorem Formalism.L2.KerInert.SharpPolyP.sp_wt (ν : ι → Fin a → ℕ) (F : (ι → Matrix (Fin a) (Fin a) ℂ) → ℂ)
    (hF : ∀ x β, (∀ τ, (x τ).det ≠ 0) → IsBor β → F (fun τ => x τ * β τ) = (∏ τ, ∏ r, β τ r r ^ ν τ r) * F x)
    (K : ι → ℕ) (P : Pol ℂ ι a)
    (hP : ∀ x, (∀ τ, (x τ).det ≠ 0) → eval (pt x) P = F x * ∏ τ, (x τ).det ^ K τ)
    (x β : ι → Matrix (Fin a) (Fin a) ℂ) (hβ : IsBor β) :
    eval (pt (fun τ => x τ * β τ)) P = (∏ τ, ∏ r, β τ r r ^ (ν τ r + K τ)) * eval (pt x) P := by sorry
