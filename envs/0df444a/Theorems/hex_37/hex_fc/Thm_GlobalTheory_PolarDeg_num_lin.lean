-- Prove2me | Theorems.hex_37.hex_fc.Thm_GlobalTheory_PolarDeg_num_lin
-- name    : GlobalTheory.PolarDeg.num_lin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:30:55.140607+00:00
-- url     : https://prove2.me/theorems/37fc14b9-c09c-53c4-a1d4-7743b4bd375e
-- title:
--   Polar Deg: num lin
-- statement:
--   The Polar Deg construction uses the num lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreeMixedLinearRoot.lean#L41-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreeMixedLinearRoot.lean#L41-L68

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeMixedLinearRoot
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d5.hex_4a.Thm_GlobalTheory_FormalLog_CZ_cons

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.PolarDeg

theorem GlobalTheory.PolarDeg.num_lin {V : Type} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (f : MultilinearMap ℝ (fun _ : Fin (n + 1) => V) ℝ)
    (hf : ∀ (v : Fin (n + 1) → V) (π : Equiv.Perm (Fin (n + 1))), f (v ∘ π) = f v) (x y : V) :
    ∑ s : Finset (Fin (n + 1)), (if s.card = 1 then f (s.piecewise (fun _ => y) (fun _ => x)) else 0) =
      ((n : ℝ) + 1) * f (Fin.cons y fun _ => x) := by sorry
