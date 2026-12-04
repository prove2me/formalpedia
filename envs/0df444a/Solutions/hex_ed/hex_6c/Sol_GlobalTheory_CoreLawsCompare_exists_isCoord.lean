-- Prove2me | solution 1 for GlobalTheory.CoreLawsCompare.exists_isCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:16:17.002488+00:00
-- url     : https://prove2.me/submissions/ca843e9f-ca0b-403a-ab13-4834ea4c2959

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_bd.hex_d7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChiProofs
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_b6.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CuspFormLaws
import Definitions.hex_b7.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RightInvariantOfCovolume
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_4e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ContinuousIffCrdA
import Theorems.hex_92.hex_70.Thm_GlobalTheory_CoreLawsCompare_exists_groupEquiv
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoreLawsCompare
open NumberField IsDedekindDomain MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D) {r : ℕ} (hr : V.rank = r)
namespace GlobalTheory.CoreLawsCompare
theorem _root_.solution {W : HSp D} (e : V = W) (hW : W.rank = r) :
    ∃ ψ, IsCoord V (e ▸ hW) (spOf W hW) ψ := by
  subst e hW
  have key : ∀ (σ : D.host.E →ₐ[D.host.F] D.host.E) (J : Matrix (Fin V.rank) (Fin V.rank) D.host.E),
      σ = ConjugateFieldNorm.cjF D.host.F → J = (spOf V rfl).Gmᵀ →
      ∃ ψ : ConjugateFieldNorm.GA D.host.F (spOf V rfl) ≃* HA (AF D.host.F) σ J,
      (∀ g, (HA.mat _ _ _ (ψ g)).val.map pInf = g.1.1.val ∧ (HA.mat _ _ _ (ψ g)).val.map pFin = g.2.1.val) ∧
      AutomorphismGroupTopologies.topG D.host.F (spOf V rfl) = TopologicalSpace.induced ψ inferInstance := by
    rintro _ _ rfl rfl
    exact exists_groupEquiv _
  obtain ⟨ψ, h1, h2⟩ := key D.sp.cm.sig V.gram (AlgHom.ext fun _ => rfl) rfl
  exact ⟨ψ, rfl, fun g => (h1 g).1, fun g => (h1 g).2, h2⟩
end GlobalTheory.CoreLawsCompare
