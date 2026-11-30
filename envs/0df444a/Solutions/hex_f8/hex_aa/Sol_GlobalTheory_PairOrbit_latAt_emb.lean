-- Prove2me | solution 1 for GlobalTheory.PairOrbit.latAt_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:19:19.038265+00:00
-- url     : https://prove2.me/submissions/36a33111-cb1e-439e-aabf-4396327d17dc

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_df.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulLeft
import Definitions.hex_59.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmallEqZero
import Definitions.hex_a4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableTranslatedLatticeFunctionsStatement
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalForms
import Definitions.hex_88.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeMeanSumEqTsumPairOrbits
import Theorems.hex_1c.hex_83.Thm_GlobalTheory_PairOrbit_vecAt_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.PairOrbit
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
namespace GlobalTheory.PairOrbit
theorem _root_.solution {γ : GL (Fin j) E} {L L' : Submodule (𝓞 E) (Fin j → E)} (h : Carries γ L L') (g : MatInf E j) :
    latAt E j L' (emb γ * g) = latAt E j L g := by
  unfold latAt
  congr 1
  ext v
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨_, (h.inv y).2 hy, ?_⟩
    have := vecAt_emb γ (((γ⁻¹ : GL (Fin j) E) : Matrix (Fin j) (Fin j) E) *ᵥ y) g
    rw [mulVec_inv] at this
    exact this.symm
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, (h y).2 hy, vecAt_emb γ y g⟩
end GlobalTheory.PairOrbit
