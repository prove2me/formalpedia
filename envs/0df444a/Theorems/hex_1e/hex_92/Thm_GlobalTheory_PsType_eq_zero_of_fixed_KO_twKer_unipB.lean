-- Prove2me | Theorems.hex_1e.hex_92.Thm_GlobalTheory_PsType_eq_zero_of_fixed_KO_twKer_unipB
-- name    : GlobalTheory.PsType.eq_zero_of_fixed_KO_twKer_unipB
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:25:06.165736+00:00
-- url     : https://prove2.me/theorems/1e92a96e-d0d4-552e-b441-0496639de1e7
-- title:
--   Ps Type: eq zero of fixed KO tw Ker unip B
-- statement:
--   The Ps Type construction uses the eq zero of fixed KO tw Ker unip B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SphericalVectorNotInBorelJacquetKernel.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SphericalVectorNotInBorelJacquetKernel.lean#L18-L24

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Definitions.hex_3c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SphericalVectorNotInBorelJacquetKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
open GlobalTheory GlobalTheory.PsType
open GlobalTheory.DepthZeroJac GlobalTheory.IwahoriInj GlobalTheory.StepData

theorem GlobalTheory.PsType.eq_zero_of_fixed_KO_twKer_unipB : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V), IsSmooth π → ∀ v ∈ twKer π (unipB k (Fin n)) 1, (∀ g ∈ KO k (Fin n), π g v = v) → v = 0 := by sorry
