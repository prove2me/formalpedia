-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW.levels_pro_g_of_continuity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:21:26.983242+00:00
-- url     : https://prove2.me/submissions/5b37282f-004e-4f29-9e4b-7a1f497e640f

import Mathlib
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_10.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_ProGTransfer
import Definitions.hex_64.hex_6c.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_OneAddPowOfSq
import Definitions.hex_ec.hex_b4.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_SmallOrderPrimeLogSumBound
import Definitions.hex_ea.hex_09.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_GramDetIsUnit
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_03.hex_29.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_LevelsProGOfSplitAlgebra
import Theorems.hex_eb.hex_7f.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ProGW_colProG
import Theorems.hex_c7.hex_eb.Thm_Formalism_L2_G_Triv_SmallOrderPrimeLogSumBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Topology Filter
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
open Formalism.UG.P
open Formalism.UG.P
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
theorem _root_.solution (hE : LocalEndHomeo) : Link4p :=
  fun D Lv u => colProG hE (Lv u) D.host.g_prime
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
