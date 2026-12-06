-- Prove2me | solution 2 for GlobalTheory.AutMult.Model.plane_disc_not_cusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:03.77799+00:00
-- url     : https://prove2.me/submissions/d538e884-7b5e-4a8a-ad2a-adac9e2890f3

import Mathlib
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstantOneNotCuspidalOfIsotropic
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2AutomorphicCharacter
import Theorems.hex_76.hex_2d.Thm_GlobalTheory_AutMult_Model_mCusp_one_of_iso
import Theorems.hex_b9.hex_2f.Thm_GlobalTheory_AutMult_isDiscreteRep_one
import Theorems.hex_aa.hex_ea.Thm_GlobalTheory_Cusp_wittIndex_plane


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta MeasureTheory NumberField Filter GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AdelicU GlobalTheory.Cusp
open GlobalTheory.Mem.Th GlobalTheory.Cusp.Model GlobalTheory.CuspDecay.Model
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.AutMult GlobalTheory.AutMult.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {χ : GA D V →* Circle}
namespace GlobalTheory.AutMult.Model
theorem _root_.solution (μ : Measure (GA D (plane D))) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] :
    IsDiscreteRep (plane D) μ (charRep 1) ∧ ¬ IsCuspidalRep (plane D) μ (charRep 1) :=
  ⟨isDiscreteRep_one _ μ, fun h => h.2 (mCusp_one_of_iso μ (by rw [wittIndex_plane]; exact one_pos))⟩
end GlobalTheory.AutMult.Model
