-- Prove2me | solution 1 for GlobalTheory.EtaProduct.proj_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:07:14.254632+00:00
-- url     : https://prove2.me/submissions/b742d828-b1da-4d38-8702-aa23c8007891

import Mathlib
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHalfIdem
import Definitions.hex_67.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtInertComponent
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_ff.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleAt
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_c0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaTildeHeckeCharSplitMulSignOfNormFormula
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.EtaProduct
namespace GlobalTheory.EtaProduct
theorem _root_.solution {A : Type} [CommRing A] (c : A →+* A) {e : A} (he : e * e = e) (hc : c e = e) (y : Aˣ) :
    GlobalTheory.InertTrivial.proj e he (y * Units.map c.toMonoidHom y) =
      GlobalTheory.InertTrivial.proj e he y * Units.map c.toMonoidHom (GlobalTheory.InertTrivial.proj e he y) := by
  rw [map_mul]
  congr 1
  refine Units.ext ?_
  change e * c y + (1 - e) = c (e * y + (1 - e))
  rw [map_add, map_mul, map_sub, map_one, hc]
end GlobalTheory.EtaProduct
