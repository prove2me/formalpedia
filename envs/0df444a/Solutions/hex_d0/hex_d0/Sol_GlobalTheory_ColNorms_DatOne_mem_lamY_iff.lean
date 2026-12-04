-- Prove2me | solution 1 for GlobalTheory.ColNorms.DatOne.mem_lamY_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:45:38.88313+00:00
-- url     : https://prove2.me/submissions/1032614d-ecbe-4b0f-a7dc-e272079534a8

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_2c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantFourth
import Definitions.hex_98.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftFrLifts
import Definitions.hex_a3.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantSecond
import Definitions.hex_55.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantSeventh

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.DatOne
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K]
namespace GlobalTheory.ColNorms.DatOne
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (q n c : ℕ) (ex : ℕ → ℕ) (v : Sp E (n + c)) :
    v ∈ LocE.lamY P q n c ex ↔ ∀ l : Fin (n + c), Formalism.L2.Col.IntAt P (((q : E) ^ LocE.scE n ex l.1)⁻¹ * v l) := by
  unfold LocE.lamY LocE.sclLat
  rw [Submodule.mem_comap]
  exact mem_localization_standardLattice P _
end GlobalTheory.ColNorms.DatOne
