-- Prove2me | Theorems.hex_36.hex_ed.Thm_GlobalTheory_UnitaryBC_Model_split_unram_const
-- name    : GlobalTheory.UnitaryBC.Model.split_unram_const
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:10:29.354198+00:00
-- url     : https://prove2.me/theorems/36ed0e04-06e5-56cd-b423-d21c9e36e363
-- title:
--   Model: split unram const
-- statement:
--   The Model construction uses the split unram const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/InfOfIsBaseChange.lean#L228-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/InfOfIsBaseChange.lean#L228-L232

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_44.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__InfOfIsBaseChange_9978331559b55c47
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions
open GlobalTheory GlobalTheory.UnitaryBC GlobalTheory.UnitaryBC.Model
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.UnitaryBC.Model.split_unram_const (w : HeightOneSpectrum (𝓞 E)) :
    IsCompAlong (constU E n) (locU n w) ((cLoc w).comp (locU n w).subtype)
        (locProd (N := fun _ : Fin 1 => n) (sum_one n) w fun _ => SmIrr.triv _) ∧
      GlobalTheory.LGrp.IsSpherical (locProd (N := fun _ : Fin 1 => n) (sum_one n) w fun _ => SmIrr.triv _) (GlobalTheory.LFun.KGL w n) := by sorry
