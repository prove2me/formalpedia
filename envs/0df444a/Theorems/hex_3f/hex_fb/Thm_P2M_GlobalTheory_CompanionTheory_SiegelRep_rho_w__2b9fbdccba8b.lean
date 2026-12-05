-- Prove2me | Theorems.hex_3f.hex_fb.Thm_P2M_GlobalTheory_CompanionTheory_SiegelRep_rho_w__2b9fbdccba8b
-- name    : P2M_GlobalTheory_CompanionTheory_SiegelRep_rho_w__2b9fbdccba8b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:42:20.500536+00:00
-- url     : https://prove2.me/theorems/3ffb7b27-00c1-51cb-a711-47d54af85911
-- title:
--   P2 M Global Theory Companion Theory Siegel Rep rho w  2b9fbdccba8b: P2 M Global Theory Companion Theory Siegel Rep rho w  2b9fbdccba8b
-- statement:
--   The P2 M Global Theory Companion Theory Siegel Rep rho w  2b9fbdccba8b construction uses the P2 M Global Theory Companion Theory Siegel Rep rho w  2b9fbdccba8b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteKTypeDecomposition.lean#L80-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteKTypeDecomposition.lean#L80-L85

import Mathlib
import Definitions.hex_b0.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFrameEquivSymm
import Definitions.hex_b7.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteKTypeDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelRep
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.RgEis GlobalTheory.CompanionTheory.SiegelFrame
variable {G : Type} [Group G] {K : Subgroup G} {V : Submodule ℂ (G → ℂ)}
variable [FiniteDimensional ℂ V]

theorem P2M_GlobalTheory_CompanionTheory_SiegelRep_rho_w__2b9fbdccba8b (hV : ∀ v ∈ V, ∀ k : K, (fun x => v (x * (k : G))) ∈ V) (k : K)
    (i : Fin (Module.finrank ℂ V)) : rho hV k (w₀ V) i = (Module.finBasis ℂ V i).1 ((k : G)⁻¹) := by sorry

alias «GlobalTheory».«CompanionTheory».«SiegelRep».«rho_w₀» := P2M_GlobalTheory_CompanionTheory_SiegelRep_rho_w__2b9fbdccba8b
