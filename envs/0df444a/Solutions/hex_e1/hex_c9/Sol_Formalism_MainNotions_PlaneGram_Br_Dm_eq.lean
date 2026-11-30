-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.Br.Dm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:43:40.08845+00:00
-- url     : https://prove2.me/submissions/bffe0adc-8c09-4082-af7e-08fbde18b736

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
import Definitions.hex_80.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_Monomial
import Definitions.hex_02.hex_7d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData
import Theorems.hex_53.hex_0b.Thm_Formalism_MainNotions_PlaneGram_Br_eC_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.PlaneGram.Br
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J]
variable (Dt : PlaneGramData.SignedChainData p O r J)
namespace Formalism.MainNotions.PlaneGram.Br
theorem _root_.solution (C0 : ℝ) : (toData Dt).Dm p C0 = Dt.Dm := by
  unfold TwistData.Dm PlaneGramData.SignedChainData.Dm
  rw [eC_eq, ← Finset.sum_mul, Nat.cast_sum]
  congr 1
  exact Fintype.sum_equiv (zE J).toEquiv _ _ (fun j => rfl)
end Formalism.MainNotions.PlaneGram.Br
