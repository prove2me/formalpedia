-- Prove2me | Theorems.hex_0f.hex_e0.Thm_P2M_GlobalTheory_CompanionTheory_BZSegComm_nonempty_ind__equiv_multiProd_b60d07e468c3
-- name    : P2M_GlobalTheory_CompanionTheory_BZSegComm_nonempty_ind__equiv_multiProd_b60d07e468c3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:07:16.397675+00:00
-- url     : https://prove2.me/theorems/0fe032ad-42a0-522c-8328-c83a9594645e
-- title:
--   P2 M Global Theory Companion Theory BZSeg Comm nonempty ind  equiv multi Prod b60d07e468c3: P2 M Global Theory Companion Theory BZSeg Comm nonempty ind  equiv multi Prod b60d07e468c3
-- statement:
--   The P2 M Global Theory Companion Theory BZSeg Comm nonempty ind  equiv multi Prod b60d07e468c3 construction uses the P2 M Global Theory Companion Theory BZSeg Comm nonempty ind  equiv multi Prod b60d07e468c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnlinkedCommuteOfIrreducible.lean#L188-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnlinkedCommuteOfIrreducible.lean#L188-L193

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_10.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedParabolicInductionReindexEquiv
import Definitions.hex_75.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerEquivUpperSwap
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EquivContra
import Definitions.hex_7d.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducible
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexive
import Definitions.hex_d1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InvTransposeInvTranspose
import Definitions.hex_48.hex_f7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_GKLocal
import Definitions.hex_44.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedCommuteOfIrreducible
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZSegComm
open Zc.Cos (invT)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_CompanionTheory_BZSegComm_nonempty_ind__equiv_multiProd_b60d07e468c3 {N : ℕ} {d : Fin 2 → ℕ} (hd : ∑ a, d a = N) (h : d 0 + d 1 = N)
    {X : Fin 2 → Type} [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
    (π : ∀ a, Representation ℂ (GL (Fin (d a)) k) (X a)) :
    Nonempty ((ind₂ (stdSum h) (extTensor (π 0) (π 1))).Equiv (multiProd (stdBlocks d hd) π)) := by sorry

alias «GlobalTheory».«CompanionTheory».«BZSegComm».«nonempty_ind₂_equiv_multiProd» := P2M_GlobalTheory_CompanionTheory_BZSegComm_nonempty_ind__equiv_multiProd_b60d07e468c3
