-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TyFinAL.wh_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:04:15.128923+00:00
-- url     : https://prove2.me/submissions/a51de3e7-050c-4a89-ade8-424d359f7c87

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_66.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PatternGroupStatement
import Definitions.hex_17.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnRecursion
import Definitions.hex_bc.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowToColumnReduction
import Definitions.hex_c7.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardJPat
import Definitions.hex_86.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClauseAToL
import Theorems.hex_2f.hex_58.Thm_GlobalTheory_CompanionTheory_PatGrp_patGroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Ty.Fin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFinAL
open ReciprocityTheory.Ty.Fin.Lq
namespace GlobalTheory.CompanionTheory.TyFinAL
theorem _root_.solution {K : Type} [Field K] [Fintype K] [DecidableEq K] {N : ℕ} {Φ : Fin N → Fin N → Prop}
    (hΦ : IsPat Φ) {E : Fin N → Fin N → K} (hE : IsPatChar Φ E) (ψ₀ : AddChar K ℂ)
    (τ : FDRep ℂ (GL (Fin N) K)) : ∃ m : ℕ, wh Φ E ψ₀ τ.character = m :=
  (GlobalTheory.CompanionTheory.PatGrp.patGroup K (Fin N) Φ hΦ).2.2 E ψ₀ hE |>.2.2.2 τ τ.ρ
end GlobalTheory.CompanionTheory.TyFinAL
