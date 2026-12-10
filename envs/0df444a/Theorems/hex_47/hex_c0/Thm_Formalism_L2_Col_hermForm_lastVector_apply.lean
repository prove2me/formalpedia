-- Prove2me | Theorems.hex_47.hex_c0.Thm_Formalism_L2_Col_hermForm_lastVector_apply
-- name    : Formalism.L2.Col.hermForm_lastVector_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T13:12:40.664356+00:00
-- url     : https://prove2.me/theorems/47c05972-f867-5666-bfee-b8c7a40992e6
-- title:
--   Col: herm Form last Vector apply
-- statement:
--   The Col construction uses the herm Form last Vector apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedXpB.lean#L47-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedXpB.lean#L47-L56

import Definitions.hex_83.hex_aa.Def_Formalism_LocalToGlobal_Columns_TiedXpU
import Definitions.hex_97.hex_af.Def_Formalism_LocalToGlobal_Columns_TiedFv
import Definitions.hex_84.hex_ab.Def_Formalism_LocalToGlobal_Columns_TiedXpB
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X} (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word)
  {n : ℕ} [NeZero n] (Λ : LevFam X.E X.K n Pr.vGs)
variable (c₀ : DiaG X.E (Pr.vT u))

theorem Formalism.L2.Col.hermForm_lastVector_apply (x : Fin n → X.E) :
    hform (hc.sig : X.E →+* X.E) (1 : Matrix (Fin n) (Fin n) X.E)
      (Pi.single (lastIdx n) (algebraMap (𝓞 X.E) X.E (Pr.piT u))) x =
      star (algebraMap (𝓞 X.E) X.E (Pr.piT u)) * x (lastIdx n) := by sorry
