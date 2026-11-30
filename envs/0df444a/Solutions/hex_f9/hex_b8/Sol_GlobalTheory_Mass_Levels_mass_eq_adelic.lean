-- Prove2me | solution 1 for GlobalTheory.Mass.Levels.mass_eq_adelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:36:16.469997+00:00
-- url     : https://prove2.me/submissions/995f76d4-f998-4134-8e1f-eb7b8330e42b

import Mathlib
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_00.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletedLatticeStabilizerCompactOpen
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Theorems.hex_ac.hex_69.Thm_GlobalTheory_Mass_Levels_comap_toLev
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_c2.hex_e2.Thm_GlobalTheory_Mass_IsFinProj_unitaryMass_eq
import Theorems.hex_95.hex_ec.Thm_GlobalTheory_Mass_existsUnique_isFinProj
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Lev MeasureTheory NumberField Matrix
open Formalism.UG (bc inclE stabAt IsTotDef Jpq)
open Formalism.L2.DIV (UA UQ UR Cl Gam)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Levels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D) (K : Subgroup (GL (Fin V.rank) (EAf D)))
namespace GlobalTheory.Mass.Levels
theorem _root_.solution : unitaryMass D.sp.cm.sig V.gram (toLev V K) = classMass (GQ V) (K.comap (finE V)) := by
  obtain ⟨π, hπ, -⟩ := existsUnique_isFinProj D.sp.cm.sig V.gram
  rw [hπ.unitaryMass_eq, comap_toLev V K hπ]
  rfl
end GlobalTheory.Mass.Levels
