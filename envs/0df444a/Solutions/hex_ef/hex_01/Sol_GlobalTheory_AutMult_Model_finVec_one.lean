-- Prove2me | solution 1 for GlobalTheory.AutMult.Model.finVec_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:02:07.620246+00:00
-- url     : https://prove2.me/submissions/1e2ca57c-167d-4697-8383-4dc1628570db

import Mathlib
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstantOneNotCuspidalOfIsotropic
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2AutomorphicCharacter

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
omit [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
namespace GlobalTheory.AutMult.Model
theorem _root_.solution (θ : InfF D) (A : CptF V) : finVec V θ A (charRep 1) = ⊤ :=
  eq_top_iff.2 fun x _ => ⟨⟨⊤, inferInstance, fun _ _ => trivial⟩, by
    change IsOpen {g : GfC V | _ = x}
    convert isOpen_univ
    exact Set.eq_univ_of_forall fun g => one_mul x⟩
end GlobalTheory.AutMult.Model
