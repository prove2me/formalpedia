-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VS.HK_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:06:36.207592+00:00
-- url     : https://prove2.me/submissions/b12a0d7c-5e89-4e5f-a910-e1a971a60230

import Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
import Definitions.hex_f6.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsU
import Theorems.hex_b0.hex_3f.Thm_Formalism_L2_FormalSeriesBounds_VS_HK_key
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs
import Theorems.hex_85.hex_57.Thm_Formalism_L2_FormalSeriesBounds_VS_GK_ind
import Theorems.hex_ca.hex_b0.Thm_Formalism_L2_FormalSeriesBounds_VS_gram_eq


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
theorem _root_.solution (o o' : Orb) (g g' : Fin 2) {μ : WVO (IS I0) → C} (hμ : GK Y p (μ * ind (o', g'))) :
    Cg V (AA Y p) (∑ col, HK Y p (lamG Y p o col g * ind (o, g)) (lamG Y p o' col g' * (μ * ind (o', g'))))
      (HK Y p (ind (o, g)) (if (o', g') = (o, 1 - g) then μ * ind (o', g') else 0)) := by
  have e := HK_key hs hG o o' g g' (GK_ind hs hG (o, g)) hμ
  rw [gram_eq] at e
  exact e
end Formalism.L2.FormalSeriesBounds.VS
