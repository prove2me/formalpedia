-- Prove2me | solution 1 for GlobalTheory.EtC.CotSheaf.sx_res_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:51:29.643281+00:00
-- url     : https://prove2.me/submissions/1f716a7e-071d-48f1-95c0-b6267f8bb40c

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_4b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SxProdIsoHomSnd
import Definitions.hex_bd.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSheafProjBundleCochainPresheafEtale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CotSheaf
open CupSpec
variable {R : Type} [CommRing R] {q N : ℕ} {I : Cx R} {n : ℤ}
namespace GlobalTheory.EtC.CotSheaf
theorem _root_.solution {E : Spc} {p : ℕ} {U V W : Scheme.{0}} (x : Sx E p U) (f : V ⟶ U) (g : W ⟶ V) :
    (x.res f).res g = x.res (g ≫ f) := by
  change _ = (E.obj (op (SimplexCategory.mk p))).map (g ≫ f).op x
  rw [op_comp, FunctorToTypes.map_comp_apply]; rfl
end GlobalTheory.EtC.CotSheaf
