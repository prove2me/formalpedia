-- Prove2me | Theorems.hex_2d.hex_e8.Thm_P2M_CompanionTheory_RgGu_NR_DerEq_Q__equiv_2faea866fc25
-- name    : P2M_CompanionTheory_RgGu_NR_DerEq_Q__equiv_2faea866fc25
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:38:26.110134+00:00
-- url     : https://prove2.me/theorems/2de87bf3-5170-56d7-aed3-892b0ddb1aed
-- title:
--   P2 M Companion Theory Rg Gu NR Der Eq Q  equiv 2faea866fc25: P2 M Companion Theory Rg Gu NR Der Eq Q  equiv 2faea866fc25
-- statement:
--   The P2 M Companion Theory Rg Gu NR Der Eq Q  equiv 2faea866fc25 construction uses the P2 M Companion Theory Rg Gu NR Der Eq Q  equiv 2faea866fc25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/ComapTwKer.lean#L249-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/ComapTwKer.lean#L249-L251

import Definitions.hex_fd.hex_c4.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Complementary
import Mathlib
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_49.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZeroStatement
import Definitions.hex_c6.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernelStatement
import Definitions.hex_95.hex_a6.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_ComapTwKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
noncomputable section
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.NR CompanionTheory.RgGu.NR.DerEq
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_CompanionTheory_RgGu_NR_DerEq_Q__equiv_2faea866fc25 (ψ : AddChar k Circle) {n t N : ℕ} (h : n + t = N) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) (g : GL (Fin n) k) (v : V) :
    Q' k ψ h π (π (emb₂ k (stdSum h) (g, 1)) v) = derRep k ψ h π g (Q' k ψ h π v) := by sorry

alias «CompanionTheory».«RgGu».«NR».«DerEq».«Q'_equiv» := P2M_CompanionTheory_RgGu_NR_DerEq_Q__equiv_2faea866fc25
