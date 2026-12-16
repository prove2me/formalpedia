-- Prove2me | solution 1 for GlobalTheory.TraitPhiOrder.eval_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:19:27.266879+00:00
-- url     : https://prove2.me/submissions/24882cf1-502e-470d-817a-f8bddce98376

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_db.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBaseOfCompleteNormalLocalCharZero
import Definitions.hex_cb.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialSupportHolds
import Definitions.hex_5f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcPeriod
import Definitions.hex_51.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryFormNonlocalMaximalStatement
import Definitions.hex_81.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryFormInLocalCone
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.TraitPhiOrder
namespace GlobalTheory.TraitPhiOrder
theorem _root_.solution {O : Type} [CommRing O] (φ : InvFun O) (hφ : IsTame φ) {X : Type} [AddCommGroup X] [Module O X]
    [Module.Finite O X] (k : ℕ) (B : X → X → ℝ) : φ.eval X (fun a b => k * B a b) = k * φ.eval X B := by
  obtain ⟨n, r, hr⟩ := Module.Finite.exists_fin' O X
  rw [φ.eval_eq hr, φ.eval_eq hr]
  exact hφ.1 n k _
end GlobalTheory.TraitPhiOrder
