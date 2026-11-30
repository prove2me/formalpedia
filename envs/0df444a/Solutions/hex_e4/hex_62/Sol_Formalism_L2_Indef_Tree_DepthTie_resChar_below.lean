-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.DepthTie.resChar_below
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:45:08.540714+00:00
-- url     : https://prove2.me/submissions/8eb930a1-9817-43ab-914f-e65b9914f584

import Definitions.hex_d4.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCond
import Definitions.hex_ea.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepRun
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_4e.hex_f0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_VwEqZeroOfNotMem
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_f1.hex_70.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCondPf
import Definitions.hex_f0.hex_73.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthTie
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthTie
open NumberField IsDedekindDomain
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.DIV Formalism.BasicNotions Formalism.L2.Indef.Tree.DepthCond
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {F : Type} [Field F] [NumberField F] [Algebra (𝓞 F) (𝓞 K)] [Algebra.IsIntegral (𝓞 F) (𝓞 K)]
namespace Formalism.L2.Indef.Tree.DepthTie
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) :
    Formalism.L2.Pj.resCharOf (Formalism.L2.Pj.placeBelow (K := F) v) = plc v := by
  have hle : (Formalism.L2.Pj.placeBelow (K := F) v).asIdeal ≤ v.asIdeal.comap (algebraMap (𝓞 F) (𝓞 K)) := le_rfl
  have hinj : Function.Injective (Ideal.quotientMap v.asIdeal (algebraMap (𝓞 F) (𝓞 K)) hle) :=
    Ideal.quotientMap_injective' le_rfl
  have : CharP (𝓞 K ⧸ v.asIdeal) (ringChar (𝓞 F ⧸ (Formalism.L2.Pj.placeBelow (K := F) v).asIdeal)) :=
    charP_of_injective_ringHom hinj _
  unfold plc Formalism.L2.Pj.resCharOf
  exact (ringChar.eq (𝓞 K ⧸ v.asIdeal) _).symm
end Formalism.L2.Indef.Tree.DepthTie
