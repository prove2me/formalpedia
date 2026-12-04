-- Prove2me | Theorems.hex_23.hex_34.Thm_Formalism_L2_G_evRat_gen
-- name    : Formalism.L2.G.evRat_gen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:21:26.101388+00:00
-- url     : https://prove2.me/theorems/23345d40-8faf-55a2-810f-7ba717fae78e
-- title:
--   G: ev Rat gen
-- statement:
--   The G construction uses the ev Rat gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/TieEvR.lean#L32-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/TieEvR.lean#L32-L62

import Definitions.hex_d1.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_EvenBlockRowActionEval
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_d7.hex_61.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieEvR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf) {Tau : Type} [Fintype Tau] {n : ℕ} {LL : Type} [Field LL]
variable {P}

theorem Formalism.L2.G.evRat_gen {h : P.m + 1 = n} {pos : (Σ v : Fin P.nV, Fin (P.n' v)) ≃ Tau} {G M : Tau → Matrix (Fin n) (Fin n) ℂ}
    {embLL : LL →+* ℂ} {lam : Tau → DomWeight n} (hb : BlockRational P h pos G M embLL lam) (r : LL)
    (f : Tau → MvPolynomial (Fin n × Fin n) ℤ) (hf : ∀ τ, f τ ∈ delSq ℤ n (lam τ)) :
    ∃ Q ∈ VtupR P LL, ∀ z : Frames G, evC P h pos G M (MvPolynomial.map embLL Q) z =
      fnOf G (shiftOf lam) 1 (embLL r • ten (fun τ => MvPolynomial.map (Int.castRingHom ℂ) (f τ))) z := by sorry
