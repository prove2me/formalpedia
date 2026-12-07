-- Prove2me | Theorems.hex_3d.hex_3b.Thm_GlobalTheory_CompanionTheory_UnitNbhd_eq_algebraMap_eSF
-- name    : GlobalTheory.CompanionTheory.UnitNbhd.eq_algebraMap_eSF
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T22:27:33.102982+00:00
-- url     : https://prove2.me/theorems/3d3b28f3-5aba-516e-9b5b-33c4d22cf2a2
-- title:
--   Unit Nbhd: eq algebra Map e SF
-- statement:
--   The Unit Nbhd construction uses the eq algebra Map e SF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOpenMulEqIdem.lean#L97-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOpenMulEqIdem.lean#L97-L108

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_3e.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalVSum
import Definitions.hex_6b.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenMulEqIdem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitNbhd
open PositivityTheory.RgEis (eSF)

theorem GlobalTheory.CompanionTheory.UnitNbhd.eq_algebraMap_eSF
    (hc : ∀ (D : D7) (a : AE D), (∀ w, compInf D.host.F D.host.E w a = 0) → (∀ v, cv D v a = 0) → a = 0)
    (D : D7) (S : Finset (Pl D)) (e : AE D) (he : IsIdem S e) :
    e = algebraMap (AF D.host.F) (AE D) (eSF S) := by sorry
