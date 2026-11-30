-- Prove2me | solution 1 for GlobalTheory.T.dual_lattice_membership_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:44:01.747712+00:00
-- url     : https://prove2.me/submissions/5ce323da-0739-460f-81a9-a4692bc0d6df

import Mathlib
import Definitions.hex_6a.hex_78.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_DualLatticeMembershipTrace
import Definitions.hex_f7.hex_cd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SumRhoEqTrace
import Definitions.hex_5d.hex_71.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_DualLatticeMembershipTraceStatement
import Theorems.hex_c1.hex_0c.Thm_GlobalTheory_CompanionTheory_SW_ThW_toA_mem_perp_latN_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.ThW
open scoped ENNReal NNReal MatrixGroups Kronecker
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (A F) ℂ), IsStdChar F ψ → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B : Matrix ι ι F) (b : Module.Basis (InfinitePlace F) ℤ (𝓞 F)) (N : ℕ), 0 < N → ∀ y : ι → F, toA y ∈ perp (chiB ψ (Bf B)) (latN F ι N : Set (ι → A F)) ↔ ∀ i v, ∃ m : ℤ, (N : ℚ) * Algebra.trace ℚ F ((b v : F) * (B *ᵥ y) i) = m := by
  first | exact @GlobalTheory.CompanionTheory.SW.ThW.toA_mem_perp_latN_iff | exact GlobalTheory.CompanionTheory.SW.ThW.toA_mem_perp_latN_iff | (intros; apply GlobalTheory.CompanionTheory.SW.ThW.toA_mem_perp_latN_iff <;> assumption)
end _root_.GlobalTheory.T
