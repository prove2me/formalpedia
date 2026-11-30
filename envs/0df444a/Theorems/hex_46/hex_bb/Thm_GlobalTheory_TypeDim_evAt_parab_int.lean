-- Prove2me | Theorems.hex_46.hex_bb.Thm_GlobalTheory_TypeDim_evAt_parab_int
-- name    : GlobalTheory.TypeDim.evAt_parab_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:10:33.57544+00:00
-- url     : https://prove2.me/theorems/46bb131f-13d2-5fe6-a503-00601cc99611
-- title:
--   Type Dim: ev At parab int
-- statement:
--   The Type Dim construction uses the ev At parab int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EvAtParabNeZero.lean#L125-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EvAtParabNeZero.lean#L125-L160

import Mathlib
import Definitions.hex_e3.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DepthZeroGoodLines
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_75.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimFiniteGLLeOne
import Definitions.hex_68.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvAtParabNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.CuspidalSupportClasses ValuativeRel
open scoped TensorProduct
open GlobalTheory GlobalTheory.TypeDim
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {r t : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {σ : Representation ℂ (GL (Fin r) k) V} {χW χV : kˣ →* ℂˣ}

theorem GlobalTheory.TypeDim.evAt_parab_int (hu : IsUnram (χW * χV⁻¹)) (p : GL (Fin (r + t)) k) (a : GL (Fin r) 𝒪[k])
    (d : GL (Fin t) 𝒪[k])
    (ha : ∀ i j, p.val (Fin.castAdd t i) (Fin.castAdd t j) = (incl k r a).val i j)
    (hd : ∀ i j, p.val (Fin.natAdd r i) (Fin.natAdd r j) = (incl k t d).val i j)
    (hc : ∀ i j, p.val (Fin.natAdd r i) (Fin.castAdd t j) = 0)
    (g : GL (Fin (r + t)) k) (f : LiftSp t σ χW χV) :
    evAt t σ χW χV (p * g) f =
      (detChar (Fin t) χW (incl k t d) : ℂ) • σ (incl k r a) (evAt t σ χW χV g f) := by sorry
