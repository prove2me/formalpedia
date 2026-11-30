-- Prove2me | Theorems.hex_37.hex_aa.Thm_Formalism_L2_Col_evFr_coord
-- name    : Formalism.L2.Col.evFr_coord
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:41:54.250233+00:00
-- url     : https://prove2.me/theorems/37aa8f80-7bbb-5b34-80dd-2520161a733b
-- title:
--   Col: ev Fr coord
-- statement:
--   The Col construction uses the ev Fr coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L186-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L186-L227

import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial Formalism.L2.DIV
open Formalism.REAL (fockF)
open Formalism.GradedWeylDivisibility (blockAct)
open scoped ComplexOrder Pointwise
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.evFr_coord (G : ι → Matrix (Fin n) (Fin n) ℂ) (s : K →+* ℂ) (lam : ι → DomWeight n) (g : ι → GL (Fin n) K)
    (F : MvPolynomial (ι × Fin n × Fin n) K) :
    evFr G (shiftOf lam) s F =
      fnOf G (shiftOf lam) (fun τ => (((g τ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map s)ᵀ)
        (MvPolynomial.map s (actP lam g⁻¹ F)) := by sorry
