-- Prove2me | solution 1 for GroundTheory.Global.charArtinConductor_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:32:28.842276+00:00
-- url     : https://prove2.me/submissions/c5a0c6d4-2fc3-4854-b27b-721487817253

import Mathlib
import Definitions.hex_66.hex_43.Def_GroundTheory_GlobalFields_Artin_ConductorInflation
import Definitions.hex_f1.hex_da.Def_GroundTheory_GlobalFields_Artin_GammaInduction
import Definitions.hex_88.hex_af.Def_GroundTheory_GlobalFields_Artin_Places
import Definitions.hex_a7.hex_17.Def_GroundTheory_GlobalFields_Artin_RelativeDiscriminantLocal
import Definitions.hex_02.hex_91.Def_GroundTheory_GlobalFields_Artin_PlacesFrobenius
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
import Definitions.hex_6b.hex_f9.Def_GroundTheory_GlobalFields_Artin_ConductorInduction
import Theorems.hex_20.hex_e8.Thm_GroundTheory_Global_charArtinConductor_autCongr
import Theorems.hex_ca.hex_07.Thm_GroundTheory_Global_localToGlobal_autCongr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField GroundTheory.LocalField Module IntermediateField
open scoped GroundTheory.Global.SemiLocal Pointwise
open GroundTheory GroundTheory.Global
open Artin
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
namespace GroundTheory.Global
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) (σ : Gal(L/K))
    (w w' : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] [w'.asIdeal.LiesOver v.asIdeal]
    (h : w' = σ • w) (F : Gal(L/K) → ℂ) :
    charArtinConductor (v.adicCompletion K) (w.adicCompletion L)
        (fun T ↦ F (σ * localToGlobal v w T * σ⁻¹)) =
      charArtinConductor (v.adicCompletion K) (w'.adicCompletion L)
        (fun T ↦ F (localToGlobal v w' T)) := by
  rw [← charArtinConductor_autCongr (SemiLocal.galEquiv v σ w w' h)]
  congr 1
  funext T
  rw [localToGlobal_autCongr v σ w w' h]
end GroundTheory.Global
