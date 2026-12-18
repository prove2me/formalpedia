-- Prove2me | solution 1 for GlobalTheory.ChainPts.SysB.RingAct.toBase_omegaMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T00:58:05.495839+00:00
-- url     : https://prove2.me/submissions/70cd9d32-4d5a-4710-98b1-b844fd1aec1a

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_27.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BarSmulDualVec
import Theorems.hex_66.hex_c1.Thm_GlobalTheory_PDivGroup_SemiHom_omega_naturality


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.GroupBplus (IsPropG TorsionMap dualVec EF_dualVec)
open GlobalTheory.RingChain
open GlobalTheory.PDivGroup GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.RingAct
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {G H : PDivGroup p O}
variable (O' : Type) [CommRing O'] [Algebra O O']
namespace GlobalTheory.ChainPts.SysB.RingAct
theorem _root_.solution (f : G ⟶ H) (w : H.omega) :
    (G.toBase O').omega (omegaMap G H f w) = omegaMap _ _ (PDivGroup.baseChangeMap O' f) ((H.toBase O').omega w) :=
  SemiHom.omega_naturality _ _ f _ (fun _ _ => rfl) w
end GlobalTheory.ChainPts.SysB.RingAct
