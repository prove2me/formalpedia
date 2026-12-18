-- Prove2me | Theorems.hex_0e.hex_1e.Thm_P2M_PositivityTheory_Rg_BcB_F_FX_Bo_Tw_FiniteStrictOrder_forall__ofFn_24afa8ff66dc
-- name    : P2M_PositivityTheory_Rg_BcB_F_FX_Bo_Tw_FiniteStrictOrder_forall__ofFn_24afa8ff66dc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T23:55:45.785985+00:00
-- url     : https://prove2.me/theorems/0e1e04a8-bf56-58fe-a37d-051c600d1fc7
-- title:
--   P2 M Positivity Theory Rg Bc B F FX Bo Tw Finite Strict Order forall  of Fn 24afa8ff66dc: P2 M Positivity Theory Rg Bc B F FX Bo Tw Finite Strict Order forall  of Fn 24afa8ff66dc
-- statement:
--   The P2 M Positivity Theory Rg Bc B F FX Bo Tw Finite Strict Order forall  of Fn 24afa8ff66dc construction uses the P2 M Positivity Theory Rg Bc B F FX Bo Tw Finite Strict Order forall  of Fn 24afa8ff66dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/StrictJoinCandidates/IntertwiningCandidates/FinStrictHolds.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/StrictJoinCandidates/IntertwiningCandidates/FinStrictHolds.lean#L21-L28

import Definitions.hex_f6.hex_8f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IntertwiningCandidates_StrictJoin
import Definitions.hex_16.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_FinIso
import Definitions.hex_da.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_FixedMonoBo
import Definitions.hex_8e.hex_16.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IntertwiningCandidates_FinStrictHolds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_3b.hex_6e.Thm_P2M_PIW_ENSpec_forall__ofFn_a8a2da7e4e0d
import Theorems.hex_22.hex_9d.Thm_P2M_PositivityTheory_Rg_BcB_F_LemDd_InfinitesimalSumDecomposition_forall__ofFn_baf090293512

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
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.SpectralAccumulation
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FX PositivityTheory.Rg.BcB.F.FX.Bo PositivityTheory.Rg.BcB.F.FX.Bo.Tw PositivityTheory.Rg.BcB.F.FX.Bo.Tw.FiniteStrictOrder
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.FX.Bo
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_PositivityTheory_Rg_BcB_F_FX_Bo_Tw_FiniteStrictOrder_forall__ofFn_24afa8ff66dc {α β : Type*} (R : α → β → Prop) {c c' : ℕ} (h : c = c') (f : Fin c → α) (g : Fin c' → β)
    (H : ∀ i, R (f i) (g (Fin.cast h i))) : List.Forall₂ R (List.ofFn f) (List.ofFn g) := by sorry

alias «PositivityTheory».«Rg».«BcB».«F».«FX».«Bo».«Tw».«FiniteStrictOrder».«forall₂_ofFn» := P2M_PositivityTheory_Rg_BcB_F_FX_Bo_Tw_FiniteStrictOrder_forall__ofFn_24afa8ff66dc
