-- Prove2me | solution 1 for RootFieldNumerics.L3.permExp_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:20:51.813868+00:00
-- url     : https://prove2.me/submissions/e86771c0-c658-43f2-b5cc-77a4e27caff7

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_6f.hex_fb.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsDegreeOneClass
import Theorems.hex_3d.hex_d9.Thm_RootFieldNumerics_L3_permExp_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics RootFieldNumerics.L3
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}
namespace RootFieldNumerics.L3
theorem _root_.solution :
    Function.Injective (permExp : (Ψ → Equiv.Perm (Fin N)) → (Ψ × Fin N) →₀ ℕ) := by
  intro σ σ' h
  funext τ
  ext i
  have h1 := DFunLike.congr_fun h (τ, i)
  rw [permExp_apply, permExp_apply] at h1
  have h2 := (σ τ i).2
  have h3 := (σ' τ i).2
  dsimp only at h1
  omega
end RootFieldNumerics.L3
