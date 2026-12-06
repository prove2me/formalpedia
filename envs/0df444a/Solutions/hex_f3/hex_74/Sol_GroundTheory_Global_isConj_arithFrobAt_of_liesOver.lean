-- Prove2me | solution 1 for GroundTheory.Global.isConj_arithFrobAt_of_liesOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:24:05.934595+00:00
-- url     : https://prove2.me/submissions/38d59632-4c96-4427-8b84-02f5ed4f1285

import Mathlib
import Definitions.hex_2d.hex_ed.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevCount
import Definitions.hex_ff.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevAbelian
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_78.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_Chebotarev
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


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
open NumberField IsDedekindDomain IntermediateField AdeleBaseChange Filter Topology Set
noncomputable section
universe u
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
namespace GroundTheory.Global
theorem _root_.solution {v : HeightOneSpectrum (𝓞 K)} (w w' : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.LiesOver v.asIdeal) (hw' : w'.asIdeal.LiesOver v.asIdeal) :
    IsConj (arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal) (arithFrobAt (𝓞 K) Gal(L/K) w'.asIdeal) :=
  isConj_arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal w'.asIdeal (hw.over.symm.trans hw'.over)
end GroundTheory.Global
