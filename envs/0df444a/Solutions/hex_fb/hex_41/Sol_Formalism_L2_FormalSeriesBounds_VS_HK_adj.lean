-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VS.HK_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:22:18.27749+00:00
-- url     : https://prove2.me/submissions/ca576eb3-d8eb-45aa-a22c-6efa144c9a69

import Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
import Definitions.hex_f6.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsU
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs
import Theorems.hex_de.hex_ef.Thm_Formalism_L2_FormalSeriesBounds_VS_GImg_cc
import Theorems.hex_7c.hex_82.Thm_Formalism_L2_FormalSeriesBounds_VS_cg_adj
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_FormalSeriesBounds_VS_diagG
import Theorems.hex_a9.hex_6f.Thm_P2M_Formalism_L2_FormalSeriesBounds_VS_diagG__5bce3e33c098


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
theorem _root_.solution (o : Orb) (r s : Fin 2) {κ κ' : WVO (IS I0) → C} (h : GK Y p κ) (h' : GK Y p κ') :
    Cg V (AA Y p) (HK Y p (lamG Y p o r s * κ) κ') (HK Y p κ (lamG' Y p o r s * κ')) := by
  have hA := cc_AA Y p
  have e := cg_adj (Y := Y) hA ((hG o).endo r s).cc ((hG o).endo' r s).cc ((hG o).adj r s) h h'
  rw [EK_map Y p ((hG o).endo r s) (diagG hs hG o r s) κ,
    EK_map Y p ((hG o).endo' r s) (diagG' hs hG o r s) κ'] at e
  exact e
end Formalism.L2.FormalSeriesBounds.VS
