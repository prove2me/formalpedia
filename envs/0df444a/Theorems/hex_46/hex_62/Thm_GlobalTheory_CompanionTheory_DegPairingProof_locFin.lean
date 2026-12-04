-- Prove2me | Theorems.hex_46.hex_62.Thm_GlobalTheory_CompanionTheory_DegPairingProof_locFin
-- name    : GlobalTheory.CompanionTheory.DegPairingProof.locFin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:56:07.890143+00:00
-- url     : https://prove2.me/theorems/466299f1-4353-52f6-8ea7-bd7c25b067eb
-- title:
--   Deg Pairing Proof: loc Fin
-- statement:
--   The Deg Pairing Proof construction uses the loc Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L86-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L86-L146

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

theorem GlobalTheory.CompanionTheory.DegPairingProof.locFin (hW : WedgeF) (hM : MulF) (hP : PairF) {K K' : Type} [NormedField K] [IsUltrametricDist K]
    [NormedField K'] [IsUltrametricDist K'] (ψ : K' ≃+* K) (hψ : ∀ y, ‖ψ y‖ = ‖y‖) {n a b : ℕ}
    (V : Matrix (Fin n) (Fin a) K) (U : Matrix (Fin n) (Fin b) K)
    (V' : Matrix (Fin n) (Fin a) K') (U' : Matrix (Fin n) (Fin b) K') (D : Matrix (Fin n) (Fin n) K)
    (h1 : (V'.map ψ)ᵀ * D * V = 0) (h2 : (V'.map ψ)ᵀ * D * U = 0) (h3 : (U'.map ψ)ᵀ * D * V = 0)
    (hV : nF V ≠ 0) (hVU : nF (fromCols V U) ≠ 0) (hV' : nF V' ≠ 0) (hVU' : nF (fromCols V' U') ≠ 0)
    (hc : ((U'.map ψ)ᵀ * D * U).det ≠ 0) :
    Real.log ‖((U'.map ψ)ᵀ * D * U).det‖ ≤
      b * Real.posLog (sz D) + (Real.log (nF (fromCols V U)) - Real.log (nF V)) +
        (Real.log (nF (fromCols V' U')) - Real.log (nF V')) := by sorry
