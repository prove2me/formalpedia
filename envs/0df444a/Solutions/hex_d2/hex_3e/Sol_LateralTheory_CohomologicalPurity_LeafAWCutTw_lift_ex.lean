-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.LeafAWCutTw.lift_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T13:59:28.743162+00:00
-- url     : https://prove2.me/submissions/d5024e8a-9fff-4a50-b0f3-04252eed5888

import Definitions.hex_e2.hex_31.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistSectionsLocallyGenerated
import Definitions.hex_f3.hex_30.Def_Development_EtaleCohomology_TateTwists_EtaleTorsionCohomologyLocalizationBasic
import Definitions.hex_b9.hex_c7.Def_Development_EtaleCohomology_TateTwists_EtaleSheafLocalizationPropertiesOfComponents
import Definitions.hex_8d.hex_26.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertibleOrder
import Definitions.hex_9b.hex_bf.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyKummerRootsOfUnitsOfInvertibleOrder
import Definitions.hex_9c.hex_8e.Def_Development_EtaleCohomology_TateTwists_TwFGenInjPf
import Definitions.hex_4d.hex_fa.Def_Development_EtaleCohomology_TateTwists_EtaleKInjectiveExtensionAlongQuasiIsoFromSingle
import Definitions.hex_51.hex_83.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAWCutTw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.EtaleFoundations
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafAWCutTw
variable {q : ℕ} [NeZero q] (i : ℤ) (M : Shv (ZMod q)) (e : ∀ U : Scheme.{0}, Prim q Γ(U, ⊤) → Sec M U)
  (hn : ∀ (V U : Scheme.{0}) (g : V ⟶ U) ζ, Sec.res g (e U ζ) = e V (ζ.map g.appTop.hom))
  (hr : ∀ (U : Scheme.{0}) (ζ ξ : Prim q Γ(U, ⊤)) (a : (ZMod q)ˣ), ξ.1 = ζ.1 ^ (a : ZMod q).val →
    e U ξ = ((a ^ i : (ZMod q)ˣ) : ZMod q).val • e U ζ)
include hn hr
namespace LateralTheory.CohomologicalPurity.LeafAWCutTw
theorem _root_.solution : ∃ φ : tw q i ⟶ M, ∀ U ζ, Sec.map φ (twGen i ζ) = e U ζ := by
  refine ⟨ObjectProperty.homMk (sheafifyLift Scheme.etaleTopology (liftP i M e hn hr) M.property), fun U ζ => ?_⟩
  have key := congrArg (fun η => (η.app (op U)).hom (Submodule.Quotient.mk (Finsupp.single ζ 1) : (twF q i).obj Γ(U, ⊤)))
    (toSheafify_sheafifyLift Scheme.etaleTopology (liftP i M e hn hr) M.property)
  refine key.trans ?_
  change Finsupp.linearCombination _ (e U) (Finsupp.single ζ 1) = _
  rw [Finsupp.linearCombination_single, one_smul]
end LateralTheory.CohomologicalPurity.LeafAWCutTw
