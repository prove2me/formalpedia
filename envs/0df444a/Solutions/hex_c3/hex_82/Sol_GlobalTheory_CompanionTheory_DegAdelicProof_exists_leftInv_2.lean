-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.DegAdelicProof.exists_leftInv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T09:50:11.631201+00:00
-- url     : https://prove2.me/submissions/2c8006bc-f0ed-4456-8c83-2cac202a9e3f

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_2b.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicDegreeFormula
import Theorems.hex_2c.hex_ab.Thm_GlobalTheory_CompanionTheory_DegreeSubmod_exists_leftInv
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
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegAdelicProof
theorem solution {K : Type} [Field K] {n k : ℕ} (M : Matrix (Fin n) (Fin k) K)
    (h : LinearIndependent K Mᵀ) : ∃ L : Matrix (Fin k) (Fin n) K, L * M = 1 := by
  first
  | exact GlobalTheory.CompanionTheory.DegreeSubmod.exists_leftInv
  | (apply GlobalTheory.CompanionTheory.DegreeSubmod.exists_leftInv <;> assumption)
