-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VS.GK.zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:07:38.950956+00:00
-- url     : https://prove2.me/submissions/dbe79f93-e421-4972-8e2d-c71713c9dd6b

import Definitions.hex_9a.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsCg
import Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
import Theorems.hex_33.hex_63.Thm_Formalism_L2_FormalSeriesBounds_VS_EK_zero
import Theorems.hex_ff.hex_a4.Thm_Formalism_BaseCaseIdentities_HasWt_zero
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_99.hex_6e.Thm_Formalism_L2_FormalSeriesBounds_VP_GoodPt_zero
import Theorems.hex_d3.hex_4a.Thm_Formalism_L2_FormalSeriesBounds_VS_GImg_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VS
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
variable (Y : FBChart C V O dd) (p : ∀ o, SelfData Y d (I0 o))
namespace Formalism.L2.FormalSeriesBounds.VS
namespace GK
theorem _root_.solution : GK Y p 0 := by
  unfold GK
  rw [EK_zero]
  first
    | exact GImg.zero (V := V) (A := AA Y p)
    | exact GImg.zero (V := V) (A := AA Y p) (cc_AA Y p)
    | exact GImg.zero (V := V) (A := AA Y p) (Y := Y)
    | exact GImg.zero (V := V) (A := AA Y p) (Y := Y) (cc_AA Y p)
end GK
end Formalism.L2.FormalSeriesBounds.VS
