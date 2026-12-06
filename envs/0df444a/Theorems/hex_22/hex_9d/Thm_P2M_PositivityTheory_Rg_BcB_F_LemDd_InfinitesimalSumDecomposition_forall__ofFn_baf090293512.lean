-- Prove2me | Theorems.hex_22.hex_9d.Thm_P2M_PositivityTheory_Rg_BcB_F_LemDd_InfinitesimalSumDecomposition_forall__ofFn_baf090293512
-- name    : P2M_PositivityTheory_Rg_BcB_F_LemDd_InfinitesimalSumDecomposition_forall__ofFn_baf090293512
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:02:35.403292+00:00
-- url     : https://prove2.me/theorems/229da29b-55eb-52db-ba46-ef6ee99233dd
-- title:
--   P2 M Positivity Theory Rg Bc B F Lem Dd Infinitesimal Sum Decomposition forall  of Fn baf090293512: P2 M Positivity Theory Rg Bc B F Lem Dd Infinitesimal Sum Decomposition forall  of Fn baf090293512
-- statement:
--   The P2 M Positivity Theory Rg Bc B F Lem Dd Infinitesimal Sum Decomposition forall  of Fn baf090293512 construction uses the P2 M Positivity Theory Rg Bc B F Lem Dd Infinitesimal Sum Decomposition forall  of Fn baf090293512 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/PolynomialPairSpaces/InfPartsHolds.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/PolynomialPairSpaces/InfPartsHolds.lean#L16-L21

import Definitions.hex_ea.hex_32.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InfParts
import Definitions.hex_1f.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_PolynomialPairSpaces_InfPartsHolds
import Theorems.hex_3b.hex_6e.Thm_P2M_PIW_ENSpec_forall__ofFn_a8a2da7e4e0d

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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.LemDd PositivityTheory.Rg.BcB.F.LemDd.InfinitesimalSumDecomposition
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_PositivityTheory_Rg_BcB_F_LemDd_InfinitesimalSumDecomposition_forall__ofFn_baf090293512 {α β : Type*} {R : α → β → Prop} :
    ∀ {c : ℕ} (f : Fin c → α) (g : Fin c → β), (∀ i, R (f i) (g i)) → List.Forall₂ R (List.ofFn f) (List.ofFn g)
  := by sorry

alias «PositivityTheory».«Rg».«BcB».«F».«LemDd».«InfinitesimalSumDecomposition».«forall₂_ofFn» := P2M_PositivityTheory_Rg_BcB_F_LemDd_InfinitesimalSumDecomposition_forall__ofFn_baf090293512
