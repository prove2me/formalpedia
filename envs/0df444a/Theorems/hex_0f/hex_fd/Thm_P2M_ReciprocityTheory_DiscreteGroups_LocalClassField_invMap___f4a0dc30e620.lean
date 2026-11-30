-- Prove2me | Theorems.hex_0f.hex_fd.Thm_P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_invMap___f4a0dc30e620
-- name    : P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_invMap___f4a0dc30e620
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:38:00.817016+00:00
-- url     : https://prove2.me/theorems/0ffd117a-2d82-59e2-b06b-04f6e33a98c5
-- title:
--   P2 M Reciprocity Theory Discrete Groups Local Class Field inv Map   f4a0dc30e620: P2 M Reciprocity Theory Discrete Groups Local Class Field inv Map   f4a0dc30e620
-- statement:
--   The P2 M Reciprocity Theory Discrete Groups Local Class Field inv Map   f4a0dc30e620 construction uses the P2 M Reciprocity Theory Discrete Groups Local Class Field inv Map   f4a0dc30e620 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/InvRes.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/InvRes.lean#L64-L67

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_cb.hex_4d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InflationH2InjectiveOfSameRamification
import Definitions.hex_01.hex_02.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InvRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}

theorem P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_invMap___f4a0dc30e620 {R : Type} [CommRing R] {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G']
    [TopologicalSpace G'] [IsTopologicalGroup G'] {M : TRep R G} {M' : TRep R G'} (Q : Pair M M') (N : Subgroup G)
    [N.Normal] (N' : Subgroup G') [N'.Normal] (hN : ∀ g ∈ N', Q.φ g ∈ N) (σ : G') :
    (invMap Q N N' hN).φ (QuotientGroup.mk σ) = QuotientGroup.mk (Q.φ σ) := by sorry

alias «ReciprocityTheory».«DiscreteGroups».«LocalClassField».«invMap_φ» := P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_invMap___f4a0dc30e620
