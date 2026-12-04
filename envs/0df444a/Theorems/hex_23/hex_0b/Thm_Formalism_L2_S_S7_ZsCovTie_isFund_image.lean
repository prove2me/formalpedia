-- Prove2me | Theorems.hex_23.hex_0b.Thm_Formalism_L2_S_S7_ZsCovTie_isFund_image
-- name    : Formalism.L2.S.S7.ZsCovTie.isFund_image
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:59:42.632235+00:00
-- url     : https://prove2.me/theorems/230b844f-5eae-5bea-b7d2-9c5d20efe218
-- title:
--   Zs Cov Tie: is Fund image
-- statement:
--   The Zs Cov Tie construction uses the is Fund image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirVolumeRatios/VolumeClassRepresentatives/ZsCovTie.lean#L18-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirVolumeRatios/VolumeClassRepresentatives/ZsCovTie.lean#L18-L95

import Definitions.hex_4d.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovSum
import Definitions.hex_f0.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovTie
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
  Formalism.MainNotions.LeviCoordinates
open scoped ENNReal Pointwise
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.ZsCovTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} (fr : Formalism.IndefR.Eqv.UI.Frames D V)
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

theorem Formalism.L2.S.S7.ZsCovTie.isFund_image (hc0 : ∀ v, D.s.cdScale V.rank (fr.ε v) ≠ 0)
    (μf : Measure (Formalism.IndefR.Eqv.UI.instV fr).Gf) [μf.IsHaarMeasure] [SigmaFinite μf]
    {s : Set (Formalism.IndefR.Eqv.UI.instV fr).GA} (hsm : MeasurableSet s)
    (hs : IsFundamentalDomain (rr_GF (Formalism.IndefR.Eqv.UI.instV fr)) s ((Formalism.IndefR.Eqv.UI.instV fr).muA μf)) :
    IsFundamentalDomain (HFinIn (AF D.host.F) D.sp.cm.sig V.gram) (Formalism.IndefR.Eqv.UI.brg fr '' s)
      (ZsCovMeas.muV fr μf) := by sorry
