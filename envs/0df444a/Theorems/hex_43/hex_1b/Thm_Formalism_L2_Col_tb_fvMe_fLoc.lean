-- Prove2me | Theorems.hex_43.hex_1b.Thm_Formalism_L2_Col_tb_fvMe_fLoc
-- name    : Formalism.L2.Col.tb_fvMe_fLoc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T13:12:47.523481+00:00
-- url     : https://prove2.me/theorems/431b2a6f-fca7-5d8d-b79d-81bb5ccb930b
-- title:
--   Col: tb fv Me f Loc
-- statement:
--   The Col construction uses the tb fv Me f Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedXpB.lean#L58-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedXpB.lean#L58-L70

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

theorem Formalism.L2.Col.tb_fvMe_fLoc (P : Pr.vT u) (hc₀ : (c₀ P).1 = Ideal.Quotient.mk P.1.asIdeal (cO X.E (Pr.piT u)))
    (t : baseDualV hc n (Pr.vT u) (tieEV hc hX hPr u P).1) (x : Fin n → X.E) (r : 𝓞 X.E)
    (ht : t.1 = fun a => inclE (F := X.F) ((tieEV hc hX hPr u P).1.adicCompletion X.F) (x a))
    (hr : algebraMap (𝓞 X.E) X.E r = star (algebraMap (𝓞 X.E) X.E (Pr.piT u)) * x (lastIdx n)) :
    fvMe hc hX hPr u c₀ P (fLoc hc n (Pr.vT u) (tieEV hc hX hPr u P).1 t) = Ideal.Quotient.mk P.1.asIdeal r := by sorry
