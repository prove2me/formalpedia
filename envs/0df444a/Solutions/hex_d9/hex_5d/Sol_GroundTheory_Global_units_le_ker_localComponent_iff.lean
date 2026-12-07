-- Prove2me | solution 1 for GroundTheory.Global.units_le_ker_localComponent_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:09:34.574477+00:00
-- url     : https://prove2.me/submissions/e8c5b038-8718-4624-8441-3c8f6c2c3811

import Mathlib
import Definitions.hex_5d.hex_d6.Def_GroundTheory_GlobalFields_GlobalReciprocity_General
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Definitions.hex_51.hex_6c.Def_GroundTheory_GlobalFields_ClassFieldConsequences_ConductorLocal
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_fb.hex_69.Def_GroundTheory_GlobalFields_Artin_InflationTower
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
import Theorems.hex_2d.hex_44.Thm_GroundTheory_Global_units_le_ker_localSymbol_charField_iff
import Theorems.hex_67.hex_87.Thm_GroundTheory_Global_ker_localComponent_heckeCharacterOfChar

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
open IsDedekindDomain NumberField IntermediateField WithZero
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (χ : Gal(L/K) →* ℂˣ) (v : HeightOneSpectrum (𝓞 K))
  (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
namespace GroundTheory.Global
theorem _root_.solution :
    (Submonoid.ofClass (v.adicCompletionIntegers K)).units ≤
        ((heckeCharacterOfChar χ).localComponent v : (v.adicCompletion K)ˣ →* Circle).ker ↔
      ∀ σ ∈ w.asIdeal.inertia Gal(L/K), χ σ = 1 := by
  rw [ker_localComponent_heckeCharacterOfChar, units_le_ker_localSymbol_charField_iff χ v w]
end GroundTheory.Global
