-- Prove2me | Theorems.hex_27.hex_22.Thm_GlobalTheory_PolarDeg_num_expand
-- name    : GlobalTheory.PolarDeg.num_expand
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:42:29.7727+00:00
-- url     : https://prove2.me/theorems/27228946-2aaf-5fe8-b7c7-1e640b15a384
-- title:
--   Polar Deg: num expand
-- statement:
--   The Polar Deg construction uses the num expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreeMixedLinearRoot.lean#L25-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreeMixedLinearRoot.lean#L25-L39

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeMixedLinearRoot
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem GlobalTheory.PolarDeg.num_expand {V : Type} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (f : MultilinearMap ℝ (fun _ : Fin (n + 1) => V) ℝ)
    (hf : ∀ (v : Fin (n + 1) → V) (π : Equiv.Perm (Fin (n + 1))), f (v ∘ π) = f v) (x y : V) (t : ℝ) :
    f (fun _ => x + t • y) =
      ∑ s : Finset (Fin (n + 1)), f (s.piecewise (fun _ => y) (fun _ => x)) * t ^ s.card := by sorry
