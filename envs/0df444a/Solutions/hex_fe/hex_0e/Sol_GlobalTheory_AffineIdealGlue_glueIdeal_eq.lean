-- Prove2me | solution 1 for GlobalTheory.AffineIdealGlue.glueIdeal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:30:47.247668+00:00
-- url     : https://prove2.me/submissions/14142fdb-df4e-4708-bbb0-0580a5dcc806

import Mathlib
import Definitions.hex_8c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSheafDataOfCompatible
import Theorems.hex_e5.hex_35.Thm_GlobalTheory_AffineIdealGlue_mem_glueIdeal
import Theorems.hex_f4.hex_6e.Thm_GlobalTheory_AffineIdealGlue_res_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GlobalTheory GlobalTheory.AffineIdealGlue
variable {X : Scheme.{0}}
variable {𝒜 : Set X.affineOpens} {k : ∀ W : X.affineOpens, Ideal Γ(X, W)}
  (hk : ∀ W ∈ 𝒜, ∀ (W' : X.affineOpens) (h : W' ≤ W),
    (k W).map (X.presheaf.map (homOfLE h).op).hom = k W')
include hk
namespace GlobalTheory.AffineIdealGlue
theorem _root_.solution {V : X.affineOpens} (hV : V ∈ 𝒜) : glueIdeal 𝒜 k V = k V := by
  apply le_antisymm
  · intro s hs
    have := mem_glueIdeal.1 hs V hV le_rfl
    erw [X.presheaf.map_id] at this
    exact this
  · intro s hs
    exact mem_glueIdeal.2 fun W hW h => res_mem hk hV h hs
end GlobalTheory.AffineIdealGlue
