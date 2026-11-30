-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.HHParts.b_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:54:35.697566+00:00
-- url     : https://prove2.me/submissions/163a9490-8b6f-436e-b871-f8277b3fbdc6

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_63.hex_ca.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_eta_le
import Theorems.hex_c7.hex_78.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_b_le_poly_fifth_mul_b
import Theorems.hex_ca.hex_ba.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_e_bounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
variable {L}
namespace Formalism.MainNotions.DIV.Proofs.HHParts
theorem _root_.solution (hN : SizeN L) (hK : SizeK L) (hLa : SizeLa L) (hBot : SizeBot L) (hEta : SizeEta L)
    (τ : D.what₂.Tau) (q : Fin D.R.m) : |(((D.hc τ).b q : ℚ) : ℝ)| ≤ 5 * szPol L ^ 5 * L.sc.b := by
  obtain ⟨e0, e1⟩ := e_bounds hN hK hLa hBot hEta τ q
  have g := (D.hc τ).gap_be q
  have g' : (((D.R.t : ℚ) + 3) / 2 : ℚ) ≤ ((D.hc τ).e q - (D.hc τ).b q : ℚ) := g
  have gr : ((D.R.t : ℝ) + 3) / 2 ≤ (((D.hc τ).e q : ℚ) : ℝ) - (((D.hc τ).b q : ℚ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 g'; push_cast at this; linarith
  have c := L.be_close τ q q
  push_cast at c
  have c' := abs_le.1 c
  have he := eta_le hN hK hEta
  have h5 := b_le_poly_fifth_mul_b (L := L)
  have ht : (0:ℝ) ≤ D.R.t := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith [c'.1, c'.2]
end Formalism.MainNotions.DIV.Proofs.HHParts
