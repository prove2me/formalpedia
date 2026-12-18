-- Prove2me | Theorems.hex_16.hex_41.Thm_P2M_PositivityTheory_Rg_BcB_F_FX_Bo_StrictJoinAlt_eq_of_forall__3f85645bc886
-- name    : P2M_PositivityTheory_Rg_BcB_F_FX_Bo_StrictJoinAlt_eq_of_forall__3f85645bc886
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T23:52:01.598489+00:00
-- url     : https://prove2.me/theorems/164112eb-77f1-52bd-b4e6-f72ed0469055
-- title:
--   P2 M Positivity Theory Rg Bc B F FX Bo Strict Join Alt eq of forall  3f85645bc886: P2 M Positivity Theory Rg Bc B F FX Bo Strict Join Alt eq of forall  3f85645bc886
-- statement:
--   The P2 M Positivity Theory Rg Bc B F FX Bo Strict Join Alt eq of forall  3f85645bc886 construction uses the P2 M Positivity Theory Rg Bc B F FX Bo Strict Join Alt eq of forall  3f85645bc886 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/StrictJoinCandidates/IntertwiningCandidates/InfsEqOfStrict.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/StrictJoinCandidates/IntertwiningCandidates/InfsEqOfStrict.lean#L69-L73

import Definitions.hex_f6.hex_8f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IntertwiningCandidates_StrictJoin
import Definitions.hex_22.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_PolynomialPairSpaces_InfUniq
import Definitions.hex_f3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwistDiscreteCsd
import Definitions.hex_59.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IntertwiningCandidates_InfsEqOfStrict
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.SpectralAccumulation
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FX PositivityTheory.Rg.BcB.F.FX.Bo PositivityTheory.Rg.BcB.F.FX.Bo.StrictJoinAlt
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.FX.Bo
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_PositivityTheory_Rg_BcB_F_FX_Bo_StrictJoinAlt_eq_of_forall__3f85645bc886 {τ : E →+* ℂ} : ∀ {l : List (Σ M : ℕ, Submodule ℂ (Sm E M))} {l₁ l₂ : List (Multiset ℂ)},
    List.Forall₂ (R τ) l l₁ → List.Forall₂ (R τ) l l₂ → l₁ = l₂
  := by sorry

alias «PositivityTheory».«Rg».«BcB».«F».«FX».«Bo».«StrictJoinAlt».«eq_of_forall₂» := P2M_PositivityTheory_Rg_BcB_F_FX_Bo_StrictJoinAlt_eq_of_forall__3f85645bc886
