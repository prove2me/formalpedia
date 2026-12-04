-- Prove2me | solution 1 for GlobalTheory.TypeBlockConj.trivOutside_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:28:42.97956+00:00
-- url     : https://prove2.me/submissions/7e14929e-16ff-4c4f-af05-a456d3b6c4e7

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValLeOneOfMemKO
import Definitions.hex_9c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimPartsAtIffBadAndOff
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeSpacesOrthogonalOfClassSumInner
import Definitions.hex_21.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjSPV
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjugateSplitPlaceEqConjugatePlaceAndEmbeddingStatement
import Definitions.hex_29.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjugateSplitPlaceUnitaryLocEqTransposeInvStatement
import Definitions.hex_44.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceUnitsCharacterEqOfAgreeOnFieldStatement
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceCompletionIsoPreservesValuationStatement
import Definitions.hex_0f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DiagUniformiserConjTransposeInvMemUpperParahoricStatement
import Definitions.hex_e3.hex_33.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockCharacterEqInvAtTransposeInvLowerBlockDetStatement
import Definitions.hex_d7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjugatePlaceCompletionIsoTame
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin GlobalTheory.BlockType GlobalTheory.SplitWeil
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.TypeBlockConj
namespace GlobalTheory.TypeBlockConj
theorem _root_.solution {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
    {T : Set (HeightOneSpectrum (𝓞 (maximalRealSubfield L)))} {x y : GA L n}
    (hx : TrivOutside T x) (hy : TrivOutside T y) : TrivOutside T (x * y) := by
  intro w hw
  have : ((x * y).1 : Matrix (Fin n) (Fin n) (AL L)) =
      (x.1 : Matrix (Fin n) (Fin n) (AL L)) * (y.1 : Matrix (Fin n) (Fin n) (AL L)) := rfl
  rw [this, Matrix.map_mul, hx w hw, hy w hw, mul_one]
end GlobalTheory.TypeBlockConj
