-- Prove2me | solution 1 for GlobalTheory.T.exists_leviSection_isotropicFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T17:39:37.053123+00:00
-- url     : https://prove2.me/submissions/14f6cdf0-f9cb-4626-9ef1-71af1306a9af

import Mathlib
import Definitions.hex_10.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviSectionIsotropicFrame
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_1a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviSectionIsotropicFrameStatement
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_62.hex_65.Thm_GlobalTheory_SphEis_exists_isLv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (j m : ℕ) (C D : Matrix (Fin n) (Fin j) E) (Z : Matrix (Fin n) (Fin m) E) (J₀ : Matrix (Fin m) (Fin m) E), Fr σ J C D Z J₀ → ∃ lv : GL (Fin j) (AF F ⊗[F] E) →* GAd σ J, IsLv σ J C D Z lv := by
  first | exact @GlobalTheory.SphEis.exists_isLv | exact GlobalTheory.SphEis.exists_isLv | (intros; apply GlobalTheory.SphEis.exists_isLv <;> assumption)
end _root_.GlobalTheory.T
