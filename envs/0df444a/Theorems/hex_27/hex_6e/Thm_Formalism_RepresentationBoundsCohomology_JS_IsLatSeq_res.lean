-- Prove2me | Theorems.hex_27.hex_6e.Thm_Formalism_RepresentationBoundsCohomology_JS_IsLatSeq_res
-- name    : Formalism.RepresentationBoundsCohomology.JS.IsLatSeq.res
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T20:04:19.999563+00:00
-- url     : https://prove2.me/theorems/276eddc9-8f7b-5ab9-b3fd-87394b8c2111
-- title:
--   Is Lat Seq: res
-- statement:
--   The Is Lat Seq construction uses the res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/TorsionKernelSplitting/TorsionKernelProofs/TheoremNFiveTopSplitHZero.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/TorsionKernelSplitting/TorsionKernelProofs/TheoremNFiveTopSplitHZero.lean#L12-L17

import Definitions.hex_53.hex_34.Def_Formalism_WachLatticeTwists_TorsionKernelSplitting_TorsionKernelProofs_TheoremNFiveTopSplit
import Definitions.hex_77.hex_dc.Def_Formalism_WachLatticeTwists_TorsionKernelSplitting_TorsionKernelProofs_TorsionLeHZero
import Definitions.hex_96.hex_de.Def_Formalism_WachLatticeTwists_TorsionKernelSplitting_TorsionKernelProofs_TheoremNFiveTopSplitHZero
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
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JS
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR

theorem Formalism.RepresentationBoundsCohomology.JS.IsLatSeq.res {O G T₂ V A : Type*} [CommRing O] [Group G] [AddCommGroup T₂] [Module O T₂]
    [AddCommGroup V] [Module O V] [AddCommGroup A] [Module O A]
    {ρ₂ : Representation O G T₂} {ρV : Representation O G V} {ρA : Representation O G A}
    {i : T₂ →ₗ[O] V} {q : V →ₗ[O] A} (h : IsLatSeq ρ₂ ρV ρA i q) (D : Subgroup G) :
    IsLatSeq (resRep ρ₂ D) (resRep ρV D) (resRep ρA D) i q := by sorry
