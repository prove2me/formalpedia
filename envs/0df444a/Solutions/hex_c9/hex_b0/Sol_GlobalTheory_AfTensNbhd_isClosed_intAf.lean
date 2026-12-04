-- Prove2me | solution 1 for GlobalTheory.AfTensNbhd.isClosed_intAf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:44:39.138599+00:00
-- url     : https://prove2.me/submissions/a5cdc84f-4c17-4cdd-ad0f-ff140b34f2dc

import Mathlib
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_f7.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitarySchrodinger_b1606ba69d90bc85
import Definitions.hex_c3.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HalfData
import Definitions.hex_19.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsClopenCompactNbhdZero
import Theorems.hex_3b.hex_ae.Thm_GlobalTheory_AfTensNbhd_isCompact_intAf
import Theorems.hex_be.hex_41.Thm_P2M_GlobalTheory_IntegralFinAdele_t2Space_finiteAdeleRing__184da85d9489


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Core.Rk.SWLaw GlobalTheory.Core.Rk.SW GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AfTensNbhd
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.AfTensNbhd
theorem _root_.solution : IsClosed (intAf F) := by
  haveI := GlobalTheory.IntegralFinAdele.t2Space_finiteAdeleRing' F
  exact (isCompact_intAf F).isClosed
end GlobalTheory.AfTensNbhd
