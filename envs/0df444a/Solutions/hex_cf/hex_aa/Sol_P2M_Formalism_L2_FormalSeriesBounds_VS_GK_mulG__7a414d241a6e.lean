-- Prove2me | solution 1 for P2M_Formalism_L2_FormalSeriesBounds_VS_GK_mulG__7a414d241a6e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:21:51.916871+00:00
-- url     : https://prove2.me/submissions/c95c1d00-799c-4bb2-9585-177c1a2697b0

import Definitions.hex_9a.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsCg
import Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
import Theorems.hex_42.hex_43.Thm_Formalism_L2_FormalSeriesBounds_VS_GK_map
import Theorems.hex_a9.hex_6f.Thm_P2M_Formalism_L2_FormalSeriesBounds_VS_diagG__5bce3e33c098
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs
import Theorems.hex_b4.hex_71.Thm_Formalism_L2_FormalSeriesBounds_VS_GImg_map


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
variable {Y p} {γ γ' : Orb → Fin 2 → Fin 2 → Pt C 1 dd} (hs : SelfSep Y p) (hG : ∀ o, GmPack Y (p o) (γ o) (γ' o))
include hs hG
namespace Formalism.L2.FormalSeriesBounds.VS
namespace GK
theorem _root_.solution (o : Orb) (r s : Fin 2) {κ : WVO (IS I0) → C} (h : GK Y p κ) : GK Y p (lamG' Y p o r s * κ) :=
  GK.map Y p ((hG o).endo' r s) (diagG' hs hG o r s) h
end GK
end Formalism.L2.FormalSeriesBounds.VS
