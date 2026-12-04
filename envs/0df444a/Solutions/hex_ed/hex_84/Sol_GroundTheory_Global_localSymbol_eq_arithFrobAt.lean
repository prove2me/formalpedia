-- Prove2me | solution 1 for GroundTheory.Global.localSymbol_eq_arithFrobAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:30:38.546903+00:00
-- url     : https://prove2.me/submissions/b1037fe7-dadb-4a03-a8f9-447d8de41aee

import Mathlib
import Definitions.hex_68.hex_35.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialLocal
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_ac.hex_c1.Def_GroundTheory_GlobalFields_CompletionAtPlace_Inertia
import Definitions.hex_b6.hex_a0.Def_GroundTheory_LocalFields_MaximalUnramifiedIntegers
import Definitions.hex_68.hex_ab.Def_GroundTheory_LocalFields_TameExtension
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Definitions.hex_4e.hex_94.Def_GroundTheory_LocalFields_LocalArtinMap
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Theorems.hex_a5.hex_47.Thm_GroundTheory_Global_normResidueSymbol_integer_sub_pow_mem
import Theorems.hex_b1.hex_46.Thm_GroundTheory_Global_decompositionMulEquiv_apply
import Theorems.hex_04.hex_8e.Thm_GroundTheory_Global_eq_decompositionToLocal_arithFrobAt
import Theorems.hex_03.hex_25.Thm_GroundTheory_Global_localSymbol_eq_symbolAt
import Theorems.hex_53.hex_af.Thm_GroundTheory_Global_ramificationIdx_integer
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.decompositionMulEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField ValuativeRel GroundTheory.LocalField SemiLocal
open scoped Pointwise
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]
  (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
namespace GroundTheory.Global
theorem _root_.solution (he : w.asIdeal.ramificationIdx (𝓞 K) = 1)
    {π : (v.adicCompletion K)ˣ} (hπ : ord (π : v.adicCompletion K) = 1) :
    localSymbol L v π = arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal := by
  let w' : PlacesOver L v := ⟨w, inferInstance⟩
  have := isMulCommutative_gal_adicCompletion L v w'
  have hM : ramificationIndex (v.adicCompletion K) (w.adicCompletion L) = 1 :=
    (ramificationIdx_integer v w).trans he
  have h := eq_decompositionToLocal_arithFrobAt v w he _
    (normResidueSymbol_integer_sub_pow_mem hM hπ)
  rw [localSymbol_eq_symbolAt L v w']
  change (((decompositionMulEquiv v w).symm
    (normResidueSymbol (v.adicCompletion K) (w.adicCompletion L) π) :
      MulAction.stabilizer Gal(L/K) w.asIdeal) : Gal(L/K)) = _
  rw [h, ← decompositionMulEquiv_apply, MulEquiv.symm_apply_apply]
  rfl
end GroundTheory.Global
