-- Prove2me | solution 1 for Formalism.L2.N.ExtNRows3.adjoint_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:22:52.005148+00:00
-- url     : https://prove2.me/submissions/bc28fe0d-74f1-4be3-acda-aecef23b4546

import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
import Definitions.hex_e5.hex_42.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefUse
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
import Definitions.hex_17.hex_25.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ExtNRowsGen
import Definitions.hex_ad.hex_2d.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_BaseRowsEqRecordRows
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_40.hex_a7.Thm_Formalism_MainNotions_product_first_zeroth_parts_Unf_adjoint
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Module
open Formalism Formalism.L2 Formalism.L2.N Formalism.L2.N.ExtNRows3
open Formalism.L2.N.ExtNRows
open Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {K : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl K Y cX}
namespace Formalism.L2.N.ExtNRows3
theorem _root_.solution {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] (A : V →ₗ[ℂ] W) (hA : Function.Surjective A) :
    Function.Injective (LinearMap.adjoint A) := by
  refine (injective_iff_map_eq_zero (LinearMap.adjoint A)).2 fun z hz => ?_
  obtain ⟨v, hv⟩ := hA z
  have h1 := LinearMap.adjoint_inner_left A v z
  rw [hz, inner_zero_left, hv] at h1
  exact inner_self_eq_zero.mp h1.symm
end Formalism.L2.N.ExtNRows3
