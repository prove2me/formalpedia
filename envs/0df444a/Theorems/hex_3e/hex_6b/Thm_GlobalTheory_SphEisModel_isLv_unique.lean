-- Prove2me | Theorems.hex_3e.hex_6b.Thm_GlobalTheory_SphEisModel_isLv_unique
-- name    : GlobalTheory.SphEisModel.isLv_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T06:05:32.911398+00:00
-- url     : https://prove2.me/theorems/3e6bffde-dee3-53f5-ba86-17777a7063ef
-- title:
--   Sph Eis Model: is Lv unique
-- statement:
--   The Sph Eis Model construction uses the is Lv unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ContinuousLvMat.lean#L204-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ContinuousLvMat.lean#L204-L208

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_9c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ContinuousLvMat
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_72.hex_d6.Thm_GlobalTheory_Mem_AnisoQuotient_cT_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open Formalism.UG (cT bc)
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.SphEisModel
open GlobalTheory.SphEis
open Formalism.UG (cT_mul cT_one)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n j m : ℕ} {J : Matrix (Fin n) (Fin n) E} {C D : Matrix (Fin n) (Fin j) E}
  {Z : Matrix (Fin n) (Fin m) E} {J₀ : Matrix (Fin m) (Fin m) E}

theorem GlobalTheory.SphEisModel.isLv_unique (f : Fr σ J C D Z J₀) {l l' : GL (Fin j) (AF F ⊗[F] E) →* GAd σ J} (h : IsLv σ J C D Z l)
    (h' : IsLv σ J C D Z l') : l = l' := by sorry
