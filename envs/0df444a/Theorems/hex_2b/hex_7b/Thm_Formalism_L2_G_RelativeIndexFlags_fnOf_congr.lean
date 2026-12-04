-- Prove2me | Theorems.hex_2b.hex_7b.Thm_Formalism_L2_G_RelativeIndexFlags_fnOf_congr
-- name    : Formalism.L2.G.RelativeIndexFlags.fnOf_congr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:25:48.43249+00:00
-- url     : https://prove2.me/theorems/2b7bb65f-f466-545a-b1b8-bd52ce3ff510
-- title:
--   Relative Index Flags: fn Of congr
-- statement:
--   The Relative Index Flags construction uses the fn Of congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/IntSpanGSmul.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/IntSpanGSmul.lean#L26-L31

import Definitions.hex_1b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescent
import Definitions.hex_c1.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_IntSpanGSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.L2.G.Cmp
variable {Tau : Type} [Fintype Tau] {n : ℕ} {LL : Type} [Field LL]

theorem Formalism.L2.G.RelativeIndexFlags.fnOf_congr (G : Tau → Matrix (Fin n) (Fin n) ℂ) (s : Tau → ℤ) (M M' : Tau → Matrix (Fin n) (Fin n) ℂ)
    (P : MvPolynomial (Tau × Fin n × Fin n) ℂ) (y y' : Frames G) (h : ∀ τ, M τ * y.1 τ = M' τ * y'.1 τ) :
    fnOf G s M P y = fnOf G s M' P y' := by sorry
