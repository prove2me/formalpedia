-- Prove2me | solution 1 for GroundTheory.Global.algebraMap_localSymbol_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:48:10.343404+00:00
-- url     : https://prove2.me/submissions/cefca718-af06-486d-8f7f-45ca1f871d41

import Mathlib
import Definitions.hex_13.hex_b0.Def_GroundTheory_GlobalFields_CompletionAtPlace_Galois
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Theorems.hex_a0.hex_a5.Thm_GroundTheory_Global_algebraMap_symbolAt_apply
import Theorems.hex_03.hex_25.Thm_GroundTheory_Global_localSymbol_eq_symbolAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField SemiLocal
open scoped Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (v : HeightOneSpectrum (𝓞 K))
variable [IsMulCommutative (L ≃ₐ[K] L)]
namespace GroundTheory.Global
theorem _root_.solution (w : PlacesOver L v) (x : (v.adicCompletion K)ˣ) (l : L) :
    algebraMap L (w.1.adicCompletion L) (localSymbol L v x l) =
      normResidueSymbol (v.adicCompletion K) (w.1.adicCompletion L) x
        (algebraMap L (w.1.adicCompletion L) l) := by
  rw [localSymbol_eq_symbolAt L v w]
  exact algebraMap_symbolAt_apply L v w x l
end GroundTheory.Global
