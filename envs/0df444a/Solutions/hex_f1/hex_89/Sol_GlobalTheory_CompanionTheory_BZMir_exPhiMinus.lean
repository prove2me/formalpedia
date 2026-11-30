-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZMir.exPhiMinus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:55:16.712121+00:00
-- url     : https://prove2.me/submissions/fffc1a71-f327-4f7e-a3e6-851737bca4bd

import Mathlib
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_ac.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetExactSmoothStatement
import Definitions.hex_49.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicFiltrationExhaustiveStatement
import Definitions.hex_da.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaOpenMirabolicStatement
import Definitions.hex_22.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCharacterEqStatement
import Definitions.hex_98.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPhiMinusExact
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_T_mirabolic_character_eq
import Theorems.hex_c0.hex_49.Thm_GlobalTheory_T_mirabolic_filtration_exhaustive
import Theorems.hex_fe.hex_a5.Thm_GlobalTheory_T_theta_open_mirabolic
import Theorems.hex_8d.hex_a4.Thm_GlobalTheory_T_twisted_jacquet_exact_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMir
namespace GlobalTheory.CompanionTheory.BZMir
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    GlobalTheory.BZMir.Fun.ExPhiMinus k := by
  intro ψ hψ n V₁ V₂ V₃ _ _ _ _ _ _ τ₁ τ₂ τ₃ h₁ h₂ h₃ f g hf hg hfg
  have hopen : IsOpen ((mirChar k ψ n).ker : Set (MirUin k (n + 1))) := by
    rw [GlobalTheory.T.mirabolic_character_eq k ψ n]
    exact GlobalTheory.T.theta_open_mirabolic k ψ hψ (n + 1) _
  exact GlobalTheory.T.twisted_jacquet_exact_smooth τ₁ τ₂ τ₃ h₁ h₂ h₃ (MirUin k (n + 1)) (mirChar k ψ n) hopen
    (GlobalTheory.T.mirabolic_filtration_exhaustive k (n + 1)) f g hf hg hfg
end GlobalTheory.CompanionTheory.BZMir
