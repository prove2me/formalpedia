-- Prove2me | solution 1 for GlobalTheory.Orb.HasOrbInt.prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:55:37.390146+00:00
-- url     : https://prove2.me/submissions/e17a9f76-af5e-4e7c-b2c3-c797a9d90851

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_92.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasOrbIntTensorOfHasOrbInt
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AutomorphicL2Unitary GlobalTheory.RestrMeas
open scoped ENNReal NNReal Topology Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {H H₁ H₂ : Type} [Group H] [MeasurableSpace H] [TopologicalSpace H] [IsTopologicalGroup H]
  [SecondCountableTopology H] [BorelSpace H] [LocallyCompactSpace H] [T2Space H]
  [Group H₁] [MeasurableSpace H₁] [TopologicalSpace H₁] [IsTopologicalGroup H₁]
  [SecondCountableTopology H₁] [BorelSpace H₁] [LocallyCompactSpace H₁] [T2Space H₁]
  [Group H₂] [MeasurableSpace H₂] [TopologicalSpace H₂] [IsTopologicalGroup H₂]
  [SecondCountableTopology H₂] [BorelSpace H₂] [LocallyCompactSpace H₂] [T2Space H₂]
  {T : Subgroup H} {T₁ : Subgroup H₁} {T₂ : Subgroup H₂} {dt₁ : Measure T₁} {dt₂ : Measure T₂}
  {dh₁ : Measure H₁} {dh₂ : Measure H₂} [dt₁.IsHaarMeasure] [dt₁.IsMulRightInvariant] [dt₂.IsHaarMeasure]
  [dt₂.IsMulRightInvariant] [SFinite dh₁] [dh₁.IsMulLeftInvariant] [SFinite dh₂] [dh₂.IsMulLeftInvariant]
  {φ₁ : H₁ → ℂ} {φ₂ : H₂ → ℂ} {c₁ c₂ : ℂ}
namespace GlobalTheory.Orb
namespace HasOrbInt
theorem _root_.solution {γ₁ : H₁} {γ₂ : H₂} {m₁ : Measure (cent γ₁)} {m₂ : Measure (cent γ₂)} [m₁.IsHaarMeasure]
    [m₁.IsMulRightInvariant] [m₂.IsHaarMeasure] [m₂.IsMulRightInvariant] {f₁ : H₁ → ℂ} {f₂ : H₂ → ℂ}
    (h₁ : HasOrbInt dh₁ γ₁ m₁ f₁ c₁) (h₂ : HasOrbInt dh₂ γ₂ m₂ f₂ c₂) :
    HasOrbInt (dh₁.prod dh₂) (γ₁, γ₂) ((m₁.prod m₂).map (prodSub (mem_cent_prod γ₁ γ₂)))
      (fun x => f₁ x.1 * f₂ x.2) (c₁ * c₂) :=
  HasQuotInt.prod (isClosed_cent _) (isClosed_cent _) _ (leftInv_conjFn le_rfl _) (leftInv_conjFn le_rfl _) h₁ h₂
end HasOrbInt
end GlobalTheory.Orb
