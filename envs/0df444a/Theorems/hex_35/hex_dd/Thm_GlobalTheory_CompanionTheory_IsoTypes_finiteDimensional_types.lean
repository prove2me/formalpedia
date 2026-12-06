-- Prove2me | Theorems.hex_35.hex_dd.Thm_GlobalTheory_CompanionTheory_IsoTypes_finiteDimensional_types
-- name    : GlobalTheory.CompanionTheory.IsoTypes.finiteDimensional_types
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T21:23:27.732947+00:00
-- url     : https://prove2.me/theorems/35dd325a-96c4-53e5-99e5-48cdac912686
-- title:
--   Iso Types: finite Dimensional types
-- statement:
--   The Iso Types construction uses the finite Dimensional types property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalKTypeFinite.lean#L21-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalKTypeFinite.lean#L21-L70

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_2d.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryKTypeFiniteStatement
import Definitions.hex_19.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalConvolutionCompactStatement
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_6a.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNonnegBump
import Definitions.hex_1b.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalKTypeFinite
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutMult
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IsoTypes
variable {G K : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {ρ : G →* (K →L[ℂ] K)}

theorem GlobalTheory.CompanionTheory.IsoTypes.finiteDimensional_types (hρ : IsUnitaryRep ρ) (hc : EnoughCompact ρ)
    (hiso : ∀ W (hW : IsIrredSubrep ρ W), isoPart hW.1.rep ρ ⊤ = ⊤)
    {C V : Type} [Group C] [AddCommGroup V] [Module ℂ V] (j : C →* G) (τ : Representation ℂ C V)
    (hfd : ∀ W (hW : IsIrredSubrep ρ W), FiniteDimensional ℂ ↥(⨆ (T : V →ₗ[ℂ] W)
      (_ : ∀ k w, T (τ k w) = hW.1.rep (j k) (T w)), LinearMap.range T : Submodule ℂ W)) :
    FiniteDimensional ℂ ↥(⨆ (T : V →ₗ[ℂ] K) (_ : ∀ k w, T (τ k w) = ρ (j k) (T w)),
      LinearMap.range T : Submodule ℂ K) := by sorry
