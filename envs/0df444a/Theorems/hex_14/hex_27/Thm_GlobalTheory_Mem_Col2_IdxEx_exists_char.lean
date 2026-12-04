-- Prove2me | Theorems.hex_14.hex_27.Thm_GlobalTheory_Mem_Col2_IdxEx_exists_char
-- name    : GlobalTheory.Mem.Col2.IdxEx.exists_char
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:58:04.062159+00:00
-- url     : https://prove2.me/theorems/142792cf-f881-5b7c-be3e-34d190413763
-- title:
--   Idx Ex: exists char
-- statement:
--   The Idx Ex construction uses the exists char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAdmissibleIntegralBasisChangeOne.lean#L63-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAdmissibleIntegralBasisChangeOne.lean#L63-L73

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_b1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharLocalEqInvTypeCharacter
import Definitions.hex_b2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevQFiniteIndexAndRoot
import Definitions.hex_71.hex_39.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalUnfoldingNonvanishingIffEventuallyNonzero
import Definitions.hex_e7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalUnfoldingIntegrandBoundedSchwartz
import Definitions.hex_1b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastTwoStepsGuarded
import Definitions.hex_ff.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGlReductionModPrime
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.IdxEx
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal
variable {X : Fields} {Pr : Primes X} {R : Ranks}
variable (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))

theorem GlobalTheory.Mem.Col2.IdxEx.exists_char {G H K : Type} [Group G] [Group H] [Field K] (C : Subgroup G) (χ : G → K) (Rel : G → H → Prop)
    (hne : ∀ r ∈ C, χ r ≠ 0) (hmul : ∀ r ∈ C, ∀ r' ∈ C, χ (r * r') = χ r * χ r')
    (hs : ∀ h, ∃ r ∈ C, Rel r h) (hm : ∀ r h r' h', Rel r h → Rel r' h' → Rel (r * r') (h * h'))
    (hw : ∀ h, ∀ r ∈ C, ∀ r' ∈ C, Rel r h → Rel r' h → χ r = χ r') :
    ∃ lam : H →* Kˣ, ∀ h, ∀ r ∈ C, Rel r h → ((lam h : Kˣ) : K) = χ r := by sorry
