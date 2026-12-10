-- Prove2me | Theorems.hex_29.hex_f0.Thm_GlobalTheory_T_heckeCharacter_conjHalfIdele_eq_prod_local
-- name    : GlobalTheory.T.heckeCharacter_conjHalfIdele_eq_prod_local
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T11:35:36.677681+00:00
-- url     : https://prove2.me/theorems/29f069a7-2e61-58e5-939b-f588ed20854b
-- title:
--   T: hecke Character conj Half Idele eq prod local
-- statement:
--   The T construction uses the hecke Character conj Half Idele eq prod local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharacterConjHalfIdeleEqProdLocalStatement.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharacterConjHalfIdeleEqProdLocalStatement.lean#L17-L18

import Mathlib
import Definitions.hex_52.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterConjHalfIdeleEqProdLocal
import Mathlib
import Definitions.hex_df.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NabBaseChange
import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ActsLinOfSplitLin
import Definitions.hex_39.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteRamifiedPlacesHeckeCharacter
import Definitions.hex_ee.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowEqSpan
import Definitions.hex_ad.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemFin
import Definitions.hex_06.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterConjHalfIdeleEqProdLocalStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR
open Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.ConjTwist GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.OnTies GlobalTheory.OnCmp GlobalTheory.BaseCmp
open Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.heckeCharacter_conjHalfIdele_eq_prod_local : ∀ (D : D7) (Q : Finset (Pl D.host.E)) (eQ : AE D), IsIdemSum eQ Q → ∀ (k : D.host.Eˣ) (y : (AE D)ˣ), (y : AE D) = Formalism.L2.JoinChr.locE D (cA D eQ) (k : D.host.E) → ∀ (c : (AE D)ˣ →* Circle) (ψ : Formalism.L2.Host.HChar D.host.E), ChrEq c ψ → ((c y : Circle) : ℂ) = ∏ P ∈ Q, ((ψ.locK (conjPl P) k : ℂˣ) : ℂ) := by sorry
