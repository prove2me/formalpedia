-- Prove2me | solution 1 for GlobalTheory.BadPt.isConnecting_rig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:02:00.03949+00:00
-- url     : https://prove2.me/submissions/2abba293-d14a-42f8-963a-985f12f7741a

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_ed.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeBijectiveOfPEqZero
import Definitions.hex_d0.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionLagrangianSign
import Theorems.hex_14.hex_77.Thm_GlobalTheory_PDivGroup_SemiHom_connecting
import Theorems.hex_37.hex_07.Thm_GlobalTheory_PDivGroup_SemiHom_rigToExt_rig
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.ConjSeq GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BadPt
variable {p : ℕ} [Fact p.Prime] {R K : Type} [CommRing R] [Field K] [Algebra R K]
  {Γ' : PDivGroup p R} {𝒜 : PDivGroup p K}
namespace GlobalTheory.BadPt
theorem _root_.solution {S S' : Type} [CommRing S] [CommRing S'] {σ : S →+* S'} {G : PDivGroup p S}
    {G' : PDivGroup p S'} (s : SemiHom σ G' G) {y : G.RigExt} {b : G.A 1} (h : G.IsConnecting (G.rigToExt y) b) :
    G'.IsConnecting (G'.rigToExt (s.rig y)) (s.app 1 b) := by
  rw [SemiHom.rigToExt_rig]
  exact s.connecting h
end GlobalTheory.BadPt
