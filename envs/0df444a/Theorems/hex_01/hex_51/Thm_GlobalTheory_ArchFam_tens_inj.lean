-- Prove2me | Theorems.hex_01.hex_51.Thm_GlobalTheory_ArchFam_tens_inj
-- name    : GlobalTheory.ArchFam.tens_inj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:00:15.065605+00:00
-- url     : https://prove2.me/theorems/01512c3a-8ae4-5068-8c33-a6ddcdae091a
-- title:
--   Arch Fam: tens inj
-- statement:
--   The Arch Fam construction uses the tens inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ArchimedeanLineIntertwinesRealSchrodinger.lean#L54-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ArchimedeanLineIntertwinesRealSchrodinger.lean#L54-L66

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionUnitaryCompactStatement
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_f3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsRhoOfAtInf
import Definitions.hex_a2.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAdmissibleFiniteFactorArchimedeanSchwartzStatement
import Definitions.hex_2c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchimedeanLineIntertwinesRealSchrodinger
import Theorems.hex_a5.hex_80.Thm_GlobalTheory_AutFunCounterexample_tens_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open GlobalTheory.ArchUniq MeasureTheory
open scoped SchwartzMap Classical
noncomputable section
open GlobalTheory GlobalTheory.ArchFam
open scoped Matrix
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.ArchFam.tens_inj {κ : Type} (r : (κ → AF F) → ℂ) (hr : ∀ x z, At (evI F) z → r (x + z) = r x)
    (x₀ : κ → AF F) (h0 : r x₀ ≠ 0) (φ₁ φ₂ : (κ → mixedEmbedding.mixedSpace F) → ℂ)
    (h : tens (evI F) φ₁ r = tens (evI F) φ₂ r) : φ₁ = φ₂ := by sorry
