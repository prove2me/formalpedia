-- Prove2me | Theorems.hex_41.hex_10.Thm_GlobalTheory_RigNorm_div_rel
-- name    : GlobalTheory.RigNorm.div_rel
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:01:19.833518+00:00
-- url     : https://prove2.me/theorems/41106d48-bc56-4435-a0f8-37964034ad8e
-- title:
--   Rig Norm: div rel
-- statement:
--   The Rig Norm construction uses the div rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRescaledLineBundlePowerIsoGenerator.lean#L135-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRescaledLineBundlePowerIsoGenerator.lean#L135-L171

import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WchartCompLe
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRescaledLineBundlePowerIsoGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat
noncomputable section
open GlobalTheory GlobalTheory.RigNorm
open Opposite TopologicalSpace

theorem GlobalTheory.RigNorm.div_rel {X Y₁ Y₂ : Scheme.{0}} (L : LB Y₁) (M : LB Y₂) (f : X ⟶ Y₁) (g : X ⟶ Y₂) (k : ℕ)
    (α₀ : LB.Gen (LB.div (powPull M g (k : ℤ)) (powPull L f (k : ℤ)))) (hα : α₀.IsGen)
    (s : ∀ p : (Fin 1 → M.ι) × (Fin 1 → L.ι),
      Γ(X, LB.wchart M (fun _ : Fin 1 => g) p.1 ⊓ LB.wchart L (fun _ : Fin 1 => f) p.2)ˣ)
    (hs : s = fun p => α₀.s p) (p q : (Fin 1 → M.ι) × (Fin 1 → L.ι)) :
    (X.presheaf.map (homOfLE (inf_le_left : (LB.wchart M (fun _ : Fin 1 => g) p.1 ⊓ LB.wchart L (fun _ : Fin 1 => f) p.2) ⊓
      (LB.wchart M (fun _ : Fin 1 => g) q.1 ⊓ LB.wchart L (fun _ : Fin 1 => f) q.2) ≤
        LB.wchart M (fun _ : Fin 1 => g) p.1 ⊓ LB.wchart L (fun _ : Fin 1 => f) p.2)).op).hom (s p).val *
    ((X.presheaf.map (homOfLE ((inf_le_inf inf_le_right inf_le_right).trans (pow_inf_le L f p.2 q.2) :
      (LB.wchart M (fun _ : Fin 1 => g) p.1 ⊓ LB.wchart L (fun _ : Fin 1 => f) p.2) ⊓
      (LB.wchart M (fun _ : Fin 1 => g) q.1 ⊓ LB.wchart L (fun _ : Fin 1 => f) q.2) ≤
        f ⁻¹ᵁ (L.U (p.2 0) ⊓ L.U (q.2 0)))).op).hom ((f.app _).hom (L.g (p.2 0) (q.2 0)).val)) ^ k =
    ((X.presheaf.map (homOfLE ((inf_le_inf inf_le_left inf_le_left).trans (pow_inf_le M g p.1 q.1) :
      (LB.wchart M (fun _ : Fin 1 => g) p.1 ⊓ LB.wchart L (fun _ : Fin 1 => f) p.2) ⊓
      (LB.wchart M (fun _ : Fin 1 => g) q.1 ⊓ LB.wchart L (fun _ : Fin 1 => f) q.2) ≤
        g ⁻¹ᵁ (M.U (p.1 0) ⊓ M.U (q.1 0)))).op).hom ((g.app _).hom (M.g (p.1 0) (q.1 0)).val)) ^ k *
    (X.presheaf.map (homOfLE (inf_le_right : (LB.wchart M (fun _ : Fin 1 => g) p.1 ⊓ LB.wchart L (fun _ : Fin 1 => f) p.2) ⊓
      (LB.wchart M (fun _ : Fin 1 => g) q.1 ⊓ LB.wchart L (fun _ : Fin 1 => f) q.2) ≤
        LB.wchart M (fun _ : Fin 1 => g) q.1 ⊓ LB.wchart L (fun _ : Fin 1 => f) q.2)).op).hom (s q).val := by sorry
