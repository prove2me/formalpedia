-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.GenMat.gMat_om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:24:45.181692+00:00
-- url     : https://prove2.me/submissions/54fd2122-b033-437a-ab0b-d95cf4ae19ac

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_7e.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GMatIsGenericFlag
import Theorems.hex_b4.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_GenMat_symm_omEmb
import Theorems.hex_7f.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_GenMat_gMat_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.GenMat
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
variable {Ψ : Type} {p q : ℕ} (Ω : Type) [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.GenMat
theorem _root_.solution (τ : Ψ) (a b : Fin q) :
    gMat p q Ω τ (omEmb p q a) (omEmb p q b) = genU Ω (rk Ψ p q) (.inr τ) a b := by
  rw [gMat_apply, symm_omEmb, symm_omEmb]
  rfl
end GlobalTheory.CompanionTheory.Ar.PB.FMX.GenMat
