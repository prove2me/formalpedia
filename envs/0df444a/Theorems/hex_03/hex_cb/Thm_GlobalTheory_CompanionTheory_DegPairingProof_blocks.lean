-- Prove2me | Theorems.hex_03.hex_cb.Thm_GlobalTheory_CompanionTheory_DegPairingProof_blocks
-- name    : GlobalTheory.CompanionTheory.DegPairingProof.blocks
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:35:08.059163+00:00
-- url     : https://prove2.me/theorems/03cb3356-0ccb-426a-806b-4c42c5389927
-- title:
--   Deg Pairing Proof: blocks
-- statement:
--   The Deg Pairing Proof construction uses the blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L543-L555
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L543-L555

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegPairingProof
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.DegPairingProof.blocks {K : Type} [Field K] (σ : K →+* K) {n a b : ℕ} (D : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin a) K) (A : Matrix (Fin n) (Fin b) K)
    (hz1 : ((fromCols B A).map σ)ᵀ * D * B = 0) (hz2 : (B.map σ)ᵀ * D * fromCols B A = 0) :
    (B.map σ)ᵀ * D * B = 0 ∧ (B.map σ)ᵀ * D * A = 0 ∧ (A.map σ)ᵀ * D * B = 0 := by sorry
