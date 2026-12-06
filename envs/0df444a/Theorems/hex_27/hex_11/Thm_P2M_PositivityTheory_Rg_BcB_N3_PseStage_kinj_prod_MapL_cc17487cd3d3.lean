-- Prove2me | Theorems.hex_27.hex_11.Thm_P2M_PositivityTheory_Rg_BcB_N3_PseStage_kinj_prod_MapL_cc17487cd3d3
-- name    : P2M_PositivityTheory_Rg_BcB_N3_PseStage_kinj_prod_MapL_cc17487cd3d3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:08:55.592778+00:00
-- url     : https://prove2.me/theorems/2711423d-cf6a-5635-a972-4b3cbcd8f414
-- title:
--   P2 M Positivity Theory Rg Bc B N3 Pse Stage kinj prod Map L cc17487cd3d3: P2 M Positivity Theory Rg Bc B N3 Pse Stage kinj prod Map L cc17487cd3d3
-- statement:
--   The P2 M Positivity Theory Rg Bc B N3 Pse Stage kinj prod Map L cc17487cd3d3 construction uses the P2 M Positivity Theory Rg Bc B N3 Pse Stage kinj prod Map L cc17487cd3d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/SphericalEmbeddings/PseStageB.lean#L82-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/SphericalEmbeddings/PseStageB.lean#L82-L145

import Definitions.hex_3e.hex_d9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_PseStageA
import Definitions.hex_72.hex_7c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_PseStageB
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
open scoped TensorProduct
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.N3 PositivityTheory.Rg.BcB.N3.PseStage
open PositivityTheory.Rg.BcB.N3 PositivityTheory.Rg.BcB.N3.Pse
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {r t : ℕ} {U X Y : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]

theorem P2M_PositivityTheory_Rg_BcB_N3_PseStage_kinj_prod_MapL_cc17487cd3d3 {π₁ : Representation ℂ (GL (Fin r) k) X} {π₁' : Representation ℂ (GL (Fin r) k) Y}
    (f : π₁.IntertwiningMap π₁') (hf : KInj k f) (π₂ : Representation ℂ (GL (Fin t) k) U) :
    KInj k (GlobalTheory.CompanionTheory.CuspStd.prod₂MapL f π₂) := by sorry

alias «PositivityTheory».«Rg».«BcB».«N3».«PseStage».«kinj_prod₂MapL» := P2M_PositivityTheory_Rg_BcB_N3_PseStage_kinj_prod_MapL_cc17487cd3d3
