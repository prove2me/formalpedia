-- Prove2me | Theorems.hex_13.hex_2c.Thm_PositivityTheory_Rg_BcB_F_FX_Bo_IsoInverse_isSubquotient_of
-- name    : PositivityTheory.Rg.BcB.F.FX.Bo.IsoInverse.isSubquotient_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:54:43.701159+00:00
-- url     : https://prove2.me/theorems/132c32eb-64d9-5ba6-9a9a-22be9514b143
-- title:
--   Iso Inverse: is Subquotient of
-- statement:
--   The Iso Inverse construction uses the is Subquotient of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/StrictJoinCandidates/IntertwiningCandidates/IsoInv.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/StrictJoinCandidates/IntertwiningCandidates/IsoInv.lean#L44-L46

import Definitions.hex_f6.hex_8f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IntertwiningCandidates_StrictJoin
import Definitions.hex_93.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IntertwiningCandidates_IsoInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FX PositivityTheory.Rg.BcB.F.FX.Bo PositivityTheory.Rg.BcB.F.FX.Bo.IsoInverse
open GlobalTheory.PRep
variable {G V V' : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
variable {ρ : Representation ℂ G V} {ρ' : Representation ℂ G V'}

theorem PositivityTheory.Rg.BcB.F.FX.Bo.IsoInverse.isSubquotient_of (L : V ≃ₗ[ℂ] V') (hL : ∀ g v, L (ρ g v) = ρ' g (L v)) :
    GlobalTheory.SmGL.IsSubquotient ρ' ρ := by sorry
