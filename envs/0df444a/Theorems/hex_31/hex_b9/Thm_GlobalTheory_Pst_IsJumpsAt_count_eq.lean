-- Prove2me | Theorems.hex_31.hex_b9.Thm_GlobalTheory_Pst_IsJumpsAt_count_eq
-- name    : GlobalTheory.Pst.IsJumpsAt.count_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:13:30.762088+00:00
-- url     : https://prove2.me/theorems/31b9d47c-a62e-5734-b2bf-b406bc828bd1
-- title:
--   Is Jumps At: count eq
-- statement:
--   The Is Jumps At construction uses the count eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDimensionalFilDR.lean#L246-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDimensionalFilDR.lean#L246-L250

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_de.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemFiniteCocyclesIffBcrisTensorCoboundary
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.CoeffExt
open Formalism.MainNotions.N (mapRep iotaOQ LocTie)
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
variable {Gw : Subgroup (Ω ≃ₐ[E] Ω)} (Bw : LocBridge l E Ω Gw O) {m : ℕ}
variable {Bw} {r : ↥Gw →* GL (Fin m) (Om l)}
variable {L : FinExt l} {r' : ↥Gw →* GL (Fin m) ↥L.1}

theorem GlobalTheory.Pst.IsJumpsAt.count_eq (h : IsModel Bw r L r') {τ : E →+* Om l} {τ' : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥L.1}
    (hτ : IsInduced Bw τ τ') {J : Multiset ℤ} (hJ : IsJumpsAt P Bw r τ J) (a : ℤ) :
    (J.count a : ℤ) = Bw.multE P L r' τ' a := by sorry
