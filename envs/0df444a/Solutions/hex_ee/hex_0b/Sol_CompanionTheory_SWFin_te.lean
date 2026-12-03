-- Prove2me | solution 1 for CompanionTheory.SWFin.te
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T18:35:09.637148+00:00
-- url     : https://prove2.me/submissions/89ad3576-ed92-4289-a75f-959aff633a22

import Definitions.hex_58.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_MainOf
import Definitions.hex_29.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PTorusEmbedding
import Definitions.hex_62.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PLineEigenvalue
import Definitions.hex_24.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PTorusModulus
import Definitions.hex_0c.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PSemidirectHaar
import Definitions.hex_be.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnipotentCoordProper
import Definitions.hex_c6.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnipotentHorizontal
import Definitions.hex_ca.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnipotentCentral
import Definitions.hex_8c.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnitsInvHaar
import Definitions.hex_c8.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PComplementArchCocompact
import Definitions.hex_c0.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PImaginaryLatticeCocompact
import Definitions.hex_ac.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PRadicalTorusModulus
import Definitions.hex_c3.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PRationalUnipotent
import Definitions.hex_dc.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnipRadicalOfRational
import Definitions.hex_bd.hex_04.Def_CompanionTheory_AutomorphicTheory_SiegelWeilFiniteness_AdelicCovolumeFinite
import Theorems.hex_8d.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_TorusEmbedding_closed_2d4f95149870
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.SWFin
open NumberField GroundTheory.Automorphic Module GroundTheory.Heights₂.Heights.FiniteCovolume
universe u
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (h : HermitianForm F E W) (v : Basis ι E W)
theorem _root_.solution : TorusEmbedding.Statement h v := by
  first
  | exact (P2M_GroundTheory_Heights__Heights_FiniteCovolume_TorusEmbedding_closed_2d4f95149870 h v)
  | (intros; exact (P2M_GroundTheory_Heights__Heights_FiniteCovolume_TorusEmbedding_closed_2d4f95149870 h v))
  | (apply P2M_GroundTheory_Heights__Heights_FiniteCovolume_TorusEmbedding_closed_2d4f95149870 <;> first | assumption | infer_instance)
