-- Prove2me | Theorems.hex_3e.hex_d0.Thm_P2M_GlobalTheory_CompanionTheory_DegPairingProof_arith__a18bff539abe
-- name    : P2M_GlobalTheory_CompanionTheory_DegPairingProof_arith__a18bff539abe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:07:46.174047+00:00
-- url     : https://prove2.me/theorems/3ed08f29-c986-58d2-9c83-aefd1775f915
-- title:
--   P2 M Global Theory Companion Theory Deg Pairing Proof arith  a18bff539abe: P2 M Global Theory Companion Theory Deg Pairing Proof arith  a18bff539abe
-- statement:
--   The P2 M Global Theory Companion Theory Deg Pairing Proof arith  a18bff539abe construction uses the P2 M Global Theory Companion Theory Deg Pairing Proof arith  a18bff539abe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L534-L541
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L534-L541

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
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

theorem P2M_GlobalTheory_CompanionTheory_DegPairingProof_arith__a18bff539abe (n K S₁ S₂ t T : ℝ) (hn : 0 ≤ n) (hK : 0 ≤ K) (h₁ : 0 ≤ S₁) (h₂ : 0 ≤ S₂) (e : T = 2 * t)
    (u₁ : T ≤ n * (K + S₁)) (u₂ : -T ≤ n * (K + S₂)) : |-t| ≤ n * (K + 1) * (1 + (S₁ + S₂)) := by sorry

alias «GlobalTheory».«CompanionTheory».«DegPairingProof».«arith₂» := P2M_GlobalTheory_CompanionTheory_DegPairingProof_arith__a18bff539abe
