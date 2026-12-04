-- Prove2me | solution 1 for GroundTheory.Global.CyclotomicSymbol.ideleClassSymbol_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:04:31.890966+00:00
-- url     : https://prove2.me/submissions/383aa741-d039-4da7-b598-083fcec59820

import Mathlib
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_49.hex_8f.Def_GroundTheory_GlobalFields_NormResidueSymbol_Rational
import Definitions.hex_99.hex_2c.Def_GroundTheory_GlobalFields_NormResidueSymbol_Surjective
import Definitions.hex_2c.hex_a2.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicBase
import Theorems.hex_0f.hex_e0.Thm_GroundTheory_Global_ideleSymbol_surjective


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
open IsDedekindDomain NumberField IdeleGroup IntermediateField
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
universe u
namespace GroundTheory.Global.CyclotomicSymbol
theorem _root_.solution {K L : Type u} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]
    (h : (diagonal K).range ≤ (ideleSymbol K L).ker) :
    Function.Surjective (ideleClassSymbol L h) := fun σ ↦
  let ⟨x, hx⟩ := ideleSymbol_surjective (K := K) (L := L) σ
  ⟨IdeleClassGroup.mk K x, hx⟩
end GroundTheory.Global.CyclotomicSymbol
