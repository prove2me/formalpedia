-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.card_GL_subtype_eq_card_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:20:02.458761+00:00
-- url     : https://prove2.me/submissions/dec90218-acaf-4d51-9377-0db09c88ed2b

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_e4.hex_03.Def_Formalism_GL3MeanSquares_GenusMassVolumeResults
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution {F : Type} [Field F] {n : ℕ} (P : Matrix (Fin n) (Fin n) F → Prop)
    (hP : ∀ A, P A → A.det = 1) :
    Nat.card {A : GL (Fin n) F // P (A : Matrix (Fin n) (Fin n) F)} = Nat.card {A : Matrix (Fin n) (Fin n) F // P A} := by
  let e : {A : GL (Fin n) F // P (A : Matrix (Fin n) (Fin n) F)} ≃ {A : Matrix (Fin n) (Fin n) F // P A} :=
    { toFun := fun A => ⟨(A.1 : Matrix (Fin n) (Fin n) F), A.2⟩
      invFun := fun A => ⟨Matrix.nonsingInvUnit A.1 (by rw [hP A.1 A.2]; exact isUnit_one), A.2⟩
      left_inv := fun A => Subtype.ext (Units.ext rfl)
      right_inv := fun A => rfl }
  exact Nat.card_congr e
end Formalism.MainNotions.StandardLattice
