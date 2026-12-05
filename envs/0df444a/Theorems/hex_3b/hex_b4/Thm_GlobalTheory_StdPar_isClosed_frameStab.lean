-- Prove2me | Theorems.hex_3b.hex_b4.Thm_GlobalTheory_StdPar_isClosed_frameStab
-- name    : GlobalTheory.StdPar.isClosed_frameStab
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T21:00:39.012012+00:00
-- url     : https://prove2.me/theorems/3bb4aa5b-a62b-50fa-95e6-7d9074526c47
-- title:
--   Std Par: is Closed frame Stab
-- statement:
--   The Std Par construction uses the is Closed frame Stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsConstAlongSingleton.lean#L369-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsConstAlongSingleton.lean#L369-L389

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open Formalism.UG (cT)
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal ComplexConjugate
open GlobalTheory GlobalTheory.StdPar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ}
variable (X Y : Matrix (Fin n) (Fin r) E) (S : Finset (Fin r))
variable {σ J X Y}

theorem GlobalTheory.StdPar.isClosed_frameStab {k : ℕ} {C : Matrix (Fin n) (Fin k) E} {L : Matrix (Fin k) (Fin n) E} (hL : L * C = 1)
    {H : Subgroup (GL (Fin k) (AF F ⊗[F] E))} (hH : IsClosed (H : Set (GL (Fin k) (AF F ⊗[F] E)))) :
    IsClosed (frameStab σ J C H : Set (GAd σ J)) := by sorry
