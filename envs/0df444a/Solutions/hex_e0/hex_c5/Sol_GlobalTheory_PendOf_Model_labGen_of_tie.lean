-- Prove2me | solution 1 for GlobalTheory.PendOf.Model.labGen_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:20:31.274068+00:00
-- url     : https://prove2.me/submissions/c5d4e4ff-c6c5-4f9d-ab0d-2af97ecf7a7e

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_38.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsLabOfOrder
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LabelSettingTameGenerator
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_a4.hex_60.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOpenSubgroup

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
variable {D : D7} (T : GlobalTheory.RowTie.WDTie D.nd D.naut)
namespace GlobalTheory.PendOf.Model
theorem _root_.solution {γ} (hγ : GenFam D γ) (h : LabAll T γ) : LabGen D := by
  refine ⟨γ, hγ, fun k w hw L hL => ?_⟩
  have : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
  rw [h k w hw, ← T.dim] at hL
  rw [h k w hw, T.inePol w L _ (hγ.2 k w hw).1]
  exact WD.inePol_eq_of_natDegree_lab _ _ _ hL
end GlobalTheory.PendOf.Model
