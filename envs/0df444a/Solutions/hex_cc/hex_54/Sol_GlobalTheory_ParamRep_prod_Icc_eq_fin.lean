-- Prove2me | solution 1 for GlobalTheory.ParamRep.prod_Icc_eq_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:31:13.098523+00:00
-- url     : https://prove2.me/submissions/05806921-da28-4eaa-be2a-8cbe39620d86

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_da.hex_20.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleOfTheorem
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_ca.hex_eb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SSAscent
import Definitions.hex_f4.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularDefinite
import Definitions.hex_27.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLatticeComplement
import Definitions.hex_b2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousIotaOQOfData
import Definitions.hex_7c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCharpolyCoeffOfMatrix
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RootsCharpolySmulMatrix
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotMemPlacesOverOfNe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ParamRep
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory.LocalInv
open GlobalTheory.IndefiniteRowSideFullHecke.NoLocalInvariantsRankParts
namespace GlobalTheory.ParamRep
theorem _root_.solution {M : Type*} [CommMonoid M] (F : ℕ → M) (t : ℕ) :
    ∏ c ∈ Finset.Icc 1 t, F c = ∏ c : Fin t, F ((c : ℕ) + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel,
    Finset.prod_range]
  exact Finset.prod_congr rfl fun c _ => by rw [add_comm]
end GlobalTheory.ParamRep
