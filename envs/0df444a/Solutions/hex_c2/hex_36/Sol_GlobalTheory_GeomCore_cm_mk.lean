-- Prove2me | solution 1 for GlobalTheory.GeomCore.cm_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:38:34.309164+00:00
-- url     : https://prove2.me/submissions/f42e660b-e011-48f1-93ff-e8eb5428977c

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_28.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RechartingsThetaSetupSameGeometricFibreAtTraitStatement
import Definitions.hex_eb.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeIsoOfTwoPadicAlgClUniformisationsStatement
import Definitions.hex_a5.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomRescaledRealisationSameGenericFibreStatement
import Definitions.hex_29.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointTransferThroughCommonGrpPullbackStatement
import Definitions.hex_9a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEndoImageTorsionPointUniformisedModelStatement
import Definitions.hex_36.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedPointOverLabelPowRNEqOneStatement
import Definitions.hex_54.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UTorsClosed
import Definitions.hex_70.hex_54.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsLatticePart
import Definitions.hex_ee.hex_fd.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_DeltaIsGreatest
import Definitions.hex_c2.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQWAutomorphismEighthPowerLatticeLabels
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_a5.hex_46.Thm_GlobalTheory_Ex_AbPartIso_Carries_eq
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_09.hex_c9.Thm_GlobalTheory_ZH_ClosedImm_Alone_eq
import Theorems.hex_e3.hex_4d.Thm_GlobalTheory_ZH_FibTorus_OnlyShort_eq
import Theorems.hex_02.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.GeomCore
variable {X : Type} [AddCommGroup X]
namespace GlobalTheory.GeomCore
theorem _root_.solution {N : ℕ} {x y : X} (h : CongMod N x y) :
    (QuotientAddGroup.mk x : X ⧸ (nsmulAddMonoidHom N : X →+ X).range) = QuotientAddGroup.mk y := by
  rw [QuotientAddGroup.eq]
  obtain ⟨w, rfl⟩ := h
  exact ⟨-w, by change N • (-w) = -(y + N • w) + y; rw [smul_neg]; abel⟩
end GlobalTheory.GeomCore
