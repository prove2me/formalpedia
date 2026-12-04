-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Idx.IdxHyp.relIndex_g_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:48:06.516527+00:00
-- url     : https://prove2.me/submissions/830fb5cb-1bad-439a-82fb-22c5dbdcac02

import Definitions.hex_58.hex_b5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGap
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_f7.hex_5a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountIdx
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Idx
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.UG.P Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.Gaps.LG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {k : ℕ} (P : Par F E k)
variable {P} {f : ℕ}
namespace Formalism.MainNotions.Gaps.CC.Idx
namespace IdxHyp
theorem _root_.solution (h : IdxHyp P f) (S : P.Splits) (i : Fin 2) (v : HeightOneSpectrum (𝓞 F))
    (hv : (P.gp i : 𝓞 F) ∈ v.asIdeal) : (P.Uloc S v).relIndex (levelV P.σ P.J v) ≠ 0 := by
  rw [h.Uloc_g S i v hv, h.J_one, congU_relIndex]
  have : Finite (v.adicCompletionIntegers F ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)) :=
    Nat.finite_of_card_ne_zero (by rw [m_card_res v, h.card_g i v hv]; exact (h.g_prime i).ne_zero)
  exact Subgroup.index_ne_zero_of_finite
end IdxHyp
end Formalism.MainNotions.Gaps.CC.Idx
