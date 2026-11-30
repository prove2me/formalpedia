-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DegPairingProof.nF_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:40:07.671542+00:00
-- url     : https://prove2.me/submissions/c4d56c51-4783-4c08-bf4f-93bc16f51609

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
namespace GlobalTheory.CompanionTheory.DegPairingProof
theorem _root_.solution {K K' ι κ : Type} [NormedField K] [NormedField K'] [Fintype κ] [DecidableEq κ]
    (ψ : K' ≃+* K) (hψ : ∀ y, ‖ψ y‖ = ‖y‖) (A : Matrix ι κ K') :
    nF (A.map ψ) = nF A := by
  unfold nF
  refine iSup_congr fun s => ?_
  have : ((A.map ψ).submatrix s id).det = ψ ((A.submatrix s id).det) := by
    exact (RingHom.map_det (ψ : K' →+* K) (A.submatrix s id)).symm
  rw [this, hψ]
end GlobalTheory.CompanionTheory.DegPairingProof
