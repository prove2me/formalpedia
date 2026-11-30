-- Prove2me | solution 1 for GroundTheory.Global.belowPlace_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:38:12.114972+00:00
-- url     : https://prove2.me/submissions/c6a371f9-707f-4856-9540-c20cae234b50

import Mathlib
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_d3.hex_54.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_InfiniteAdeleRingMapInfiniteAdeleRingMap
import Definitions.hex_b4.hex_af.Def_GroundTheory_GlobalFields_NormResidueSymbol_RestrictNormalInfiniteLocalSymbol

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
open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.ComplexEmbedding
  SemiLocal AdeleBaseChange IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (L M : Type*) [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
variable (v : HeightOneSpectrum (𝓞 K))
omit [NumberField K] [NumberField L] [NumberField M]
namespace GroundTheory.Global
theorem _root_.solution (u : PlacesOver M v) : (belowPlace L M v u).1 = below L u.1 :=
  rfl
end GroundTheory.Global
