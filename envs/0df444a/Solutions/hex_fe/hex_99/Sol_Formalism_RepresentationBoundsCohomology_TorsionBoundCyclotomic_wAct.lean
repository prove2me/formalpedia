-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.wAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:53:54.21978+00:00
-- url     : https://prove2.me/submissions/0f7f24ea-ee4a-4c1e-bcfc-271ff13ed55b

import Definitions.hex_fe.hex_6e.Def_Formalism_WachLatticeTwists_HodgeTateChains_StatWChain
import Definitions.hex_5b.hex_df.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_CancelRight
import Definitions.hex_f9.hex_2b.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MapmapSubOne
import Theorems.hex_c8.hex_f2.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_wActU
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Matrix
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatWAct := by
  intro ℓ _ As AA WC OC _ _ _ _ _ _ jA ι φ Gg _ H act GK _ inc r ρ πs ξ x M0 h0 W ϑ A g gA τ hι hal hA hg hϑ hx hnz
  have h := wActU ℓ As AA WC OC jA ι φ Gg H act GK inc r ρ πs ξ x M0 h0 W ϑ A g gA τ 1 hι hal hA hg hϑ
    (by rw [map_one, map_one, one_mul]; exact hx) hnz
  rwa [one_pow, one_smul] at h
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
