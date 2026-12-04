-- Prove2me | Theorems.hex_16.hex_8d.Thm_GlobalTheory_Pst_local_ext
-- name    : GlobalTheory.Pst.local_ext
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:13:30.637925+00:00
-- url     : https://prove2.me/theorems/168d3319-ecbd-5874-8b5e-2ae98db8163f
-- title:
--   Pst: local ext
-- statement:
--   The Pst construction uses the local ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDimensionalFilDR.lean#L172-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDimensionalFilDR.lean#L172-L189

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

theorem GlobalTheory.Pst.local_ext {L₁ L₂ : FinExt l} (h : L₁.1 ≤ L₂.1) (r : ↥Gw →* GL (Fin m) ↥L₁.1) :
    (Bw.IsCrysE P L₂ (mapRep (IntermediateField.inclusion h).toRingHom r) ↔ Bw.IsCrysE P L₁ r) ∧
    (Bw.IsdRE P L₂ (mapRep (IntermediateField.inclusion h).toRingHom r) ↔ Bw.IsdRE P L₁ r) ∧
    (Bw.IsPotCrysE P L₂ (mapRep (IntermediateField.inclusion h).toRingHom r) ↔ Bw.IsPotCrysE P L₁ r) ∧
    ∀ (τ : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥L₁.1) (a : ℤ),
      Bw.multE P L₂ (mapRep (IntermediateField.inclusion h).toRingHom r)
        ((IntermediateField.inclusion h).comp τ) a = Bw.multE P L₁ r τ a := by sorry
