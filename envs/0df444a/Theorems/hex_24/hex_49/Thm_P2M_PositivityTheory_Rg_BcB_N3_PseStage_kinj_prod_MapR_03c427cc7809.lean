-- Prove2me | Theorems.hex_24.hex_49.Thm_P2M_PositivityTheory_Rg_BcB_N3_PseStage_kinj_prod_MapR_03c427cc7809
-- name    : P2M_PositivityTheory_Rg_BcB_N3_PseStage_kinj_prod_MapR_03c427cc7809
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:08:41.594559+00:00
-- url     : https://prove2.me/theorems/24495673-d5b9-50f8-be98-60e79f4542a7
-- title:
--   P2 M Positivity Theory Rg Bc B N3 Pse Stage kinj prod Map R 03c427cc7809: P2 M Positivity Theory Rg Bc B N3 Pse Stage kinj prod Map R 03c427cc7809
-- statement:
--   The P2 M Positivity Theory Rg Bc B N3 Pse Stage kinj prod Map R 03c427cc7809 construction uses the P2 M Positivity Theory Rg Bc B N3 Pse Stage kinj prod Map R 03c427cc7809 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/SphericalEmbeddings/PseStageB.lean#L17-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/SphericalEmbeddings/PseStageB.lean#L17-L80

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

theorem P2M_PositivityTheory_Rg_BcB_N3_PseStage_kinj_prod_MapR_03c427cc7809 (π₁ : Representation ℂ (GL (Fin r) k) U) {π₂ : Representation ℂ (GL (Fin t) k) X}
    {π₂' : Representation ℂ (GL (Fin t) k) Y} (f : π₂.IntertwiningMap π₂') (hf : KInj k f) :
    KInj k (GlobalTheory.CompanionTheory.CuspStd.prod₂MapR π₁ f) := by sorry

alias «PositivityTheory».«Rg».«BcB».«N3».«PseStage».«kinj_prod₂MapR» := P2M_PositivityTheory_Rg_BcB_N3_PseStage_kinj_prod_MapR_03c427cc7809
