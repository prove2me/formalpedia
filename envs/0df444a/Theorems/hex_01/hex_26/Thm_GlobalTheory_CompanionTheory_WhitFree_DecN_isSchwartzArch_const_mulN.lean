-- Prove2me | Theorems.hex_01.hex_26.Thm_GlobalTheory_CompanionTheory_WhitFree_DecN_isSchwartzArch_const_mulN
-- name    : GlobalTheory.CompanionTheory.WhitFree.DecN.isSchwartzArch_const_mulN
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:52:32.836915+00:00
-- url     : https://prove2.me/theorems/012619ce-b3ab-59b9-b82e-7f6f600aaaf6
-- title:
--   Dec N: is Schwartz Arch const mul N
-- statement:
--   The Dec N construction uses the is Schwartz Arch const mul N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzBruhatFactorizableDecomposition.lean#L186-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzBruhatFactorizableDecomposition.lean#L186-L189

import Mathlib
import Definitions.hex_f5.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramNear
import Definitions.hex_a2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SchwartzBruhatEqSumPure
import Definitions.hex_1e.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjections
import Definitions.hex_19.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatFactorizableDecomposition
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WhitFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WhitFree.DecN
open NumberField IsDedekindDomain GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.Dec
open PI.VolStabS.PositiveNearLattice PI.VolStabS.AdmissibleCompactSupport
open scoped Topology
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E] {d : ℕ} (b : Module.Basis (Fin d) F E)

theorem GlobalTheory.CompanionTheory.WhitFree.DecN.isSchwartzArch_const_mulN {n M : ℕ} {φ : (Fin n → Fin M → Ainf F ⊗[F] E) → ℂ} (h : IsSchwartzArch φ) (c : ℂ) :
    IsSchwartzArch fun X => φ X * c := by sorry
