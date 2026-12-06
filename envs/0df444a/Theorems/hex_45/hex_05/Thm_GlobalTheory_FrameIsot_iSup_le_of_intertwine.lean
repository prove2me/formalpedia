-- Prove2me | Theorems.hex_45.hex_05.Thm_GlobalTheory_FrameIsot_iSup_le_of_intertwine
-- name    : GlobalTheory.FrameIsot.iSup_le_of_intertwine
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:49:15.523366+00:00
-- url     : https://prove2.me/theorems/4505c3f7-1576-52e9-b558-d5f9622bbffe
-- title:
--   Frame Isot: i Sup le of intertwine
-- statement:
--   The Frame Isot construction uses the i Sup le of intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsotypicSumEqOfFramesInnerConj.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsotypicSumEqOfFramesInnerConj.lean#L24-L34

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_13.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SignAtBasePlaceEqEmbedding
import Definitions.hex_c0.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockFrameConjugationIdentity
import Definitions.hex_8c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreClausesOfWeakCharacterisation
import Definitions.hex_9c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKilledEqOfEqualMultiplicitiesStatement
import Definitions.hex_dc.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateModelsMultiplicityEqual
import Definitions.hex_c6.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotypicSumEqOfFramesInnerConj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.CuspMult
open GlobalTheory GlobalTheory.FrameIsot
variable {H S X : Type} [Group H] [AddCommGroup S] [Module ℂ S] [AddCommGroup X] [Module ℂ X]

theorem GlobalTheory.FrameIsot.iSup_le_of_intertwine (σ₁ σ₂ : Representation ℂ H S) (ρ : Representation ℂ H X) (C : Submodule ℂ X)
    (T : S →ₗ[ℂ] S) (hT : Function.Surjective T) (hc : ∀ g s, σ₁ g (T s) = T (σ₂ g s)) :
    (⨆ f ∈ homInto σ₁ ρ C, LinearMap.range f) ≤ ⨆ f ∈ homInto σ₂ ρ C, LinearMap.range f := by sorry
