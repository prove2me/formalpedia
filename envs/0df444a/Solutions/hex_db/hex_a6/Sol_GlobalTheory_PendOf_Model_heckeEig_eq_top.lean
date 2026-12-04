-- Prove2me | solution 1 for GlobalTheory.PendOf.Model.heckeEig_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:29:38.491486+00:00
-- url     : https://prove2.me/submissions/d51cadea-3309-4c35-9f23-9b620988ff07

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_38.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsLabOfOrder
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LabelSettingTameGenerator
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_a4.hex_60.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOpenSubgroup
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PendOf GlobalTheory.PendOf.Model
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open Polynomial Module GlobalTheory.WeilDeligne Formalism.CyclotomicNorms
open TensorProduct
variable {D : D7}
namespace GlobalTheory.PendOf.Model
theorem _root_.solution (i : D.nd.Loc) [Subsingleton (D.nd.X i)] (x : D.nd.X i) :
    heckeEig (D.nd.T i) (D.nd.act i) x = ⊤ := by
  refine iInf_eq_top.mpr fun f => eq_top_iff.mpr fun v _ => Module.End.mem_eigenspace_iff.mpr ?_
  have hf : f = algebraMap (D.nd.O i) (D.nd.T i) ((f : D.nd.X i → D.nd.O i) x) :=
    Subtype.ext (funext fun y => by rw [Subsingleton.elim y x]; rfl)
  conv_lhs => rw [hf, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.baseChange_smul]
  rw [algebraMap_smul, LinearMap.smul_apply]
  congr 1
  exact LinearMap.congr_fun (LinearMap.baseChange_id) v
end GlobalTheory.PendOf.Model
