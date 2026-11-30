-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.ringDataObjects.chain_from_primitive_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:52:12.486146+00:00
-- url     : https://prove2.me/submissions/ff5d76d0-3017-4da1-bc3c-42c7a3d3eba1

import Definitions.hex_8f.hex_63.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_CompositeOfChainHolds
import Definitions.hex_34.hex_ce.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_SplitExt
import Definitions.hex_09.hex_54.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_ChainWithExtensionOfSplit
import Theorems.hex_0a.hex_15.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_bridge
import Theorems.hex_67.hex_c3.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_displayFree
import Theorems.hex_17.hex_93.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_idem
import Theorems.hex_d4.hex_e3.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_ring_objects_exist
import Theorems.hex_ac.hex_71.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_stageC
import Theorems.hex_d0.hex_ff.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_x0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.RepresentationBoundsCohomology.BR
namespace Formalism.RepresentationBoundsCohomology.ringDataObjects
theorem _root_.solution : ChainFromPrimitiveData := by
  intro O _ _ _ _ X _ T d _ _ G _ r π t ht bl χ₁ ε g₀ hyp L ϖ hϖ
  obtain ⟨hP, hA, h2, hG3, hε⟩ := hyp
  obtain ⟨eB, e₁, hI⟩ := idem O X T d G r π t bl χ₁ ε hP hA h2
  obtain ⟨m, jj, a, hja, hsep⟩ := x0 O X T d G r π t bl χ₁ ε hP eB e₁ hI hG3 g₀ hε L ϖ hϖ
  refine ⟨eB, e₁, fun x => ϖ ^ L • ∑ i, jj i x • (eB x * a i x * eB x),
    ⟨hI, ⟨m, jj, a, hja, rfl⟩, hsep⟩, ?_⟩
  intro O' _ _ _ _ _ _ e he hspl
  obtain ⟨b1, b2, b3, b4⟩ := bridge O X T d G r π eB hI.1 hI.2.2.1 m jj a hja (ϖ ^ L)
  obtain ⟨cP, cA, cI, cX, cv⟩ := stageC O O' e he X T d G r π t bl χ₁ ε hP hA eB e₁ hI g₀ _ b1 b2 b3 b4
    hsep hspl
  obtain ⟨D, hD, ⟨i1, i2, i3, i4, i5⟩, i3', hT⟩ := ring_objects_exist O' X (bcT O' T) d G (bcR O' r) π t ht bl _ _
    cP cA _ _ cI g₀ _ cX
  have hpπ : D.p D.π' = π := by
    obtain ⟨-, -, -, -, h, -⟩ := hD
    exact h
  refine ⟨D, hD, ⟨i1, i2, i3', i4, i5, hT, fun Z => ?_⟩, fun Z => by rw [hpπ]; exact cv Z⟩
  exact displayFree O' X (bcT O' T) d G (bcR O' r) π t ht bl _ _ cP cA _ _ cI g₀ _ cX D hD hT Z
end Formalism.RepresentationBoundsCohomology.ringDataObjects
