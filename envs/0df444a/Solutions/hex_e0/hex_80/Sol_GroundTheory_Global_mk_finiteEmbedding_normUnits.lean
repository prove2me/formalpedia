-- Prove2me | solution 1 for GroundTheory.Global.mk_finiteEmbedding_normUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:03:56.035873+00:00
-- url     : https://prove2.me/submissions/fb9b13be-1003-4f88-98f0-d0231563cbfc

import Mathlib
import Definitions.hex_99.hex_21.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialFinite
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Theorems.hex_35.hex_84.Thm_GroundTheory_Global_ideleClassNorm_mk
import Theorems.hex_d5.hex_37.Thm_GroundTheory_Global_ideleNorm_finiteEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.ideleClassNorm_mk



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField SemiLocal AdeleBaseChange IdeleGroup
open scoped Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)] (v : HeightOneSpectrum (𝓞 K))
omit [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]
namespace GroundTheory.Global
theorem _root_.solution (w : PlacesOver L v) (z : (w.1.adicCompletion L)ˣ) :
    IdeleClassGroup.mk K (finiteEmbedding v
        (LocalField.normUnits (v.adicCompletion K) (w.1.adicCompletion L) z)) =
      ideleClassNorm K L (IdeleClassGroup.mk L (finiteEmbedding w.1 z)) := by
  rw [ideleClassNorm_mk, ideleNorm_finiteEmbedding]
  obtain ⟨w, hw⟩ := w
  have h := (below_eq_iff w v).2 hw
  subst h
  rfl
end GroundTheory.Global
