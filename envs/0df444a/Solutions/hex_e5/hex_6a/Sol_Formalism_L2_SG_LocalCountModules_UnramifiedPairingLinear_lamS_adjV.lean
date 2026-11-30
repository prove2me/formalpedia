-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.lamS_adjV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:12:05.363225+00:00
-- url     : https://prove2.me/submissions/e4e9ebdb-9248-4996-b516-d9535005ef8f

import Definitions.hex_ee.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_BRawHeadColsRight
import Definitions.hex_50.hex_73.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_ProjPSurjective
import Theorems.hex_ef.hex_3a.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_cj_bRaw_single
import Theorems.hex_62.hex_8d.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_lamS_cjT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}
variable {Z₁ Z₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) O}
variable (hcj : ∀ x, cj (cj x) = x) (hO : ∀ x ∈ O, cj x ∈ O)
  (hu₁ : IsUnit (Z₁.map O.subtype).det) (hu₂ : IsUnit (Z₂.map O.subtype).det)
include hcj hO hu₁ hu₂
namespace Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
theorem _root_.solution (γ : MbMod Z₁ ≃ₗ[O] MbMod Z₂) (hb : γ (bCls Z₁) = bCls Z₂)
    (he : γ (eCl Z₁) = eCl Z₂) (y' : Fin (r + 1) → O) :
    lamS O cj Z₂ (adjV O cj hO hu₁ γ hb he y') = lamS O cj Z₁ y' := by
  rw [lamS_cjT O cj Z₂ hu₂ _ (adjW O cj γ y') (fun b => rfl), adjW, uLift_last,
    cj_bRaw_single O cj hcj]
end Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
