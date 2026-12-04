-- Prove2me | Theorems.hex_36.hex_c7.Thm_Formalism_L2_S_S7_ZsCovFin_finCond_brg
-- name    : Formalism.L2.S.S7.ZsCovFin.finCond_brg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:00:09.122146+00:00
-- url     : https://prove2.me/theorems/36c7bec0-d66a-5676-bc71-ee0be5e8ae3b
-- title:
--   Zs Cov Fin: fin Cond brg
-- statement:
--   The Zs Cov Fin construction uses the fin Cond brg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirVolumeRatios/VolumeClassRepresentatives/ZsCovFin.lean#L150-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirVolumeRatios/VolumeClassRepresentatives/ZsCovFin.lean#L150-L163

import Definitions.hex_36.hex_24.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasLev
import Definitions.hex_63.hex_35.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.ZsCovFin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}

theorem Formalism.L2.S.S7.ZsCovFin.finCond_brg (fr : Formalism.IndefR.Eqv.UI.Frames D V) (hΛ : fr.Λ = Formalism.IndefR.Eqv.UI.Lv D V)
    (x : (Formalism.IndefR.Eqv.UI.instV fr).GA) :
    (∀ y, y ∈ latHat D.host.F D.host.E (L0c D V) ↔
      (finMat D.sp.cm.sig V.gram (Formalism.IndefR.Eqv.UI.brg fr x)).mulVec y ∈ latHat D.host.F D.host.E (L0c D V)) ↔
    x.2 ∈ (Formalism.IndefR.Eqv.UI.instV fr).Kset := by sorry
