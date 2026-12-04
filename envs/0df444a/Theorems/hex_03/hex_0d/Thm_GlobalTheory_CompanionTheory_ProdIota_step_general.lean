-- Prove2me | Theorems.hex_03.hex_0d.Thm_GlobalTheory_CompanionTheory_ProdIota_step_general
-- name    : GlobalTheory.CompanionTheory.ProdIota.step_general
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:20:18.408359+00:00
-- url     : https://prove2.me/theorems/030d8fdd-074f-5665-913c-39c6499e61a0
-- title:
--   Prod Iota: step general
-- statement:
--   The Prod Iota construction uses the step general property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductReverseContragredientHolds.lean#L65-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductReverseContragredientHolds.lean#L65-L75

import Mathlib
import Definitions.hex_71.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_UnlinkedIrreducibility_ProdIotaRev
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_57.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductRepresentationReorderEquiv
import Definitions.hex_43.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiProdCompInvTranspose
import Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EquivContra
import Definitions.hex_2e.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassTwistNeg
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_c9.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductReverseContragredientHolds
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.JHMult
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ProdIota
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.ProdIota.step_general {h N : ℕ} (d : Fin h → ℕ) (hd : ∑ a, d a = N) (hrev : ∑ a, d (Fin.rev a) = N)
    {X : Fin h → Type} [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
    {Y : Fin h → Type} [∀ a, AddCommGroup (Y a)] [∀ a, Module ℂ (Y a)]
    (π : ∀ a, Representation ℂ (GL (Fin (d a)) k) (X a))
    (σ : ∀ a, Representation ℂ (GL (Fin (d (Fin.rev a))) k) (Y a))
    (φ : ∀ a, Nonempty (Representation.Equiv ((π (Fin.rev a)).comp (GlobalTheory.TypeTame.invTranspose (d (Fin.rev a)))) (σ a))) :
    Nonempty (Representation.Equiv ((multiProd (stdBlocks d hd) π).comp (GlobalTheory.TypeTame.invTranspose N))
      (multiProd (stdBlocks (fun a => d (Fin.rev a)) hrev) σ)) := by sorry
