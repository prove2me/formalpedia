-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.topsAtM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T09:50:55.578484+00:00
-- url     : https://prove2.me/submissions/a5551f05-f6bb-46e9-90f2-6a3bd892d7cc

import Definitions.hex_d8.hex_f3.Def_Formalism_WachLatticeTwists_HodgeTateChains_GammaIterateMatrixCongruence
import Definitions.hex_f4.hex_4e.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_FrobeniusPowerCongruenceHolds
import Definitions.hex_63.hex_71.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbation
import Definitions.hex_a2.hex_52.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MemSmulTopOf
import Theorems.hex_7a.hex_4d.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_genM
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0
import Theorems.hex_4e.hex_fd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_ll
import Theorems.hex_a1.hex_54.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_tbFull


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
theorem _root_.solution : StatTopsAtM := by
  intro ℓ _ u s H0 hs h2 hu
  obtain ⟨hv, h1, h22, hsm⟩ := genM ℓ u s H0 hs h2 hu
  refine ⟨fun U a n d D hd => ll ℓ _ _ h1 (fun _ => h22) hv U a n d D hd,
    fun U h0U hne D => h0 ℓ _ _ h1 (fun _ => h22) hv U h0U hne D,
    fun e d U D L K T φ ψ hd => tbFull ℓ u _ s _ e d hs h2 hsm hu hv U D L K T φ ψ hd⟩
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
