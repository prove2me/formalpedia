-- Prove2me | solution 1 for GlobalTheory.Vert.chiLenPic_shortExact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:41:46.525343+00:00
-- url     : https://prove2.me/submissions/6f9bd627-3be6-4a0e-b513-1426df9959c4

import Mathlib
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Theorems.hex_42.hex_fb.Thm_GlobalTheory_Vert_chiLen_shortExact
import Theorems.hex_ea.hex_16.Thm_GlobalTheory_Twist_shortExact_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.Twist GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Vert
variable {X Y : Scheme.{0}} (R : Type) [CommRing R] [Algebra R Γ(X, ⊤)]
variable {F G : X.Modules} {M N : LB X} {S : ShortComplex X.Modules}
variable {R}
namespace GlobalTheory.Vert
theorem _root_.solution (hS : S.ShortExact) (h₁ : FiniteLenTwists R S.X₁)
    (h₃ : FiniteLenTwists R S.X₃) :
    chiLenPic R S.X₂ = chiLenPic R S.X₁ + chiLenPic R S.X₃ := by
  funext c
  obtain ⟨M, hM, rfl⟩ := cls_surj c
  have := chiLen_shortExact (Twist.shortExact_map hM hS) (h₁ M hM) (h₃ M hM)
  exact this
end GlobalTheory.Vert
