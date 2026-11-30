-- Prove2me | Theorems.hex_2d.hex_54.Thm_Formalism_MainNotions_LemmaBAlt_step1
-- name    : Formalism.MainNotions.LemmaBAlt.step1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:21:58.128145+00:00
-- url     : https://prove2.me/theorems/2d541344-e2ee-4eae-9db7-7135ac1e3355
-- title:
--   Lemma BAlt: step1
-- statement:
--   The Lemma BAlt construction uses the step1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/SelfDualLatticesOneOrbit.lean#L33-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/SelfDualLatticesOneOrbit.lean#L33-L90

import Definitions.hex_cb.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_NmHContrPos
import Definitions.hex_5b.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ExteriorWedgeSqZero
import Definitions.hex_14.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_SelfDualLatticesOneOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {A : Type} [CommRing A] [IsDomain A] {k : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.step1 (p : ℕ) (hp : p.Prime) (W : A) (hW : W ≠ 0) (hsq : W ^ 2 = (p : A)) (e : ℕ)
    (L L' L2 L2' : Matrix (Finset (Fin k)) (Finset (Fin k)) A) (h1 : L * L' = 1) (h2 : L2' * L2 = 1)
    (hF : ∀ I J, (p : A) ∣ L' I J ^ (p ^ e) - L2' I J)
    (Kv : Finset (Fin k) → A) (o : ℕ) (hd : ∀ J, W ^ o ∣ Matrix.vecMul Kv L J) (J : Finset (Fin k)) :
    W ^ (o * p ^ e) ∣ Matrix.vecMul (powC (p ^ e) Kv) L2 J ∧
    (W ^ (o + 1) ∣ Matrix.vecMul Kv L J → W ^ (o * p ^ e + 1) ∣ Matrix.vecMul (powC (p ^ e) Kv) L2 J ∧
      (0 < e → W ^ (o * p ^ e + 2) ∣ Matrix.vecMul (powC (p ^ e) Kv) L2 J)) := by sorry
