-- Prove2me | Theorems.hex_0c.hex_52.Thm_GlobalTheory_CompanionTheory_Jp_SplitPair_eq_single
-- name    : GlobalTheory.CompanionTheory.Jp.SplitPair.eq_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:30:15.140368+00:00
-- url     : https://prove2.me/theorems/0c52c57e-66d4-5bee-a29e-1f1b1a07fc09
-- title:
--   Split Pair: eq single
-- statement:
--   The Split Pair construction uses the eq single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterPairingLocalHermitian.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterPairingLocalHermitian.lean#L34-L44

import Mathlib
import Definitions.hex_aa.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KvFintype
import Definitions.hex_83.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatrixMomentSurjectiveConj
import Definitions.hex_8e.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterPairingLocalHermitian
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_CMVal_SuppAt_eq_single
import Theorems.hex_23.hex_0a.Thm_GlobalTheory_SplitDetChar_eq_single
import Theorems.hex_52.hex_b0.Thm_GlobalTheory_TorusUnit_IsMultiplicative_eq_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory.CompanionTheory.Jp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.SplitPair
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.Jp.SplitPair.eq_single (v : HeightOneSpectrum (𝓞 F)) (y : AF F)
    (hi : ∀ w, evInf F w y = 0) (hf : ∀ v' ≠ v, evFin F v' y = 0) :
    y = pairA F 0 (singleV F v (evFin F v y)) := by sorry
