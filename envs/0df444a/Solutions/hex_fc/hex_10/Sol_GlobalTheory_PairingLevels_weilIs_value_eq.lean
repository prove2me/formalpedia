-- Prove2me | solution 1 for GlobalTheory.PairingLevels.weilIs_value_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:43:35.532723+00:00
-- url     : https://prove2.me/submissions/75ab90e4-9560-41e1-a002-f482d1e2aa31

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsValueEq
import Theorems.hex_26.hex_b5.Thm_GlobalTheory_PairingLevels_commVal_eq
import Theorems.hex_cd.hex_72.Thm_GlobalTheory_CommutatorPairing_commIsOf_iff
import Theorems.hex_ee.hex_64.Thm_GlobalTheory_CommutatorPairing_gm_unitRes
import Theorems.hex_93.hex_48.Thm_P2M_GlobalTheory_CommutatorPairing_overLE___bed2ac08eb35
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_e5.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_inj
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CommutatorPairing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PairingLevels
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] (L : LB A.left)
variable {L} {Y : Over S} {D D' : FreeAbelianGroup (Y.left ⟶ A.left)} {f f' : ValFam L Y}
namespace GlobalTheory.PairingLevels
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) (hL : L.IsLB) {t : LB.Gen (Theta A L)}
    (ht : t.IsGen) {k : ℤ} {l : ℕ} {T : Over S} {x y : T ⟶ A} {c c' : Γ(T.left, ⊤)ˣ}
    (h : WeilIs A L (k * l) x y c) (h' : WeilIs A L k (x ^ l) y c') : c = c' := by
  refine unit_ext fun p _ => ?_
  obtain ⟨V, hV, ⟨θx, θy, hx, hy⟩, H⟩ := h p
  obtain ⟨V', hV', ⟨θx', θy', hx', hy'⟩, H'⟩ := h' p
  let z : (V ⊓ V').toScheme := ⟨p, hV, hV'⟩
  let s := overLE (inf_le_left : V ⊓ V' ≤ V)
  let s' := overLE (inf_le_right : V ⊓ V' ≤ V')
  choose J hJ using fun χ : (overRes (V ⊓ V')).left ⟶ A.left => exists_chart hL (χ z)
  have e₁ := (commIsOf_iff hL _ _ _).1 (H θx θy hx hy) _ s 1 z J hJ
  have e₂ := (commIsOf_iff hL _ _ _).1 (H' θx' θy' hx' hy') _ s' 1 z J hJ
  have e₃ := commVal_eq hG hA hL ht θx θy θx' θy' s s'
    (by rw [hx, hx', ← Category.assoc, ← Category.assoc, overLE_ι, overLE_ι, MonObj.comp_pow])
    (by rw [hy, hy', ← Category.assoc, ← Category.assoc, overLE_ι, overLE_ι]) (z := z) hJ
  have f₁ := gm_unitRes V c (T.left.homOfLE (inf_le_left : V ⊓ V' ≤ V)) z
  have f₂ := gm_unitRes V' c' (T.left.homOfLE (inf_le_right : V ⊓ V' ≤ V')) z
  rw [Scheme.homOfLE_ι] at f₁ f₂
  exact gm_inj (V ⊓ V').ι z (U := ⊤) (U' := ⊤) trivial trivial (f₁.symm.trans (e₁.symm.trans (e₃.trans (e₂.trans f₂))))
end GlobalTheory.PairingLevels
