-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.r1
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:10:25.544831+00:00
-- url     : https://prove2.me/submissions/1a804bd9-4e61-4f9e-9777-042e157d2eb4

import Definitions.hex_0b.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_CupK
import Definitions.hex_03.hex_d4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_CastTRfl
import Theorems.hex_30.hex_1f.Thm_CrystallineSemistableComparison_Onto_cupL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
theorem solution (hC : CupLaws) {M : Model l K} {D : ℕ} (S : Sq M D) {a' n : ℕ} (x : Hdg M.q a' n) {A β T : ℕ}
    (sl : Hdg S.P.q (A + a') (T + n) →ₗ[K] Hdg M.q β n) (ψ : Module.Dual K (Hdg M.q β n))
    {e f i j : ℕ} (hp : e + f = A) (hT : i + j = T) (u : Hdg M.q e i) (v : Hdg M.q f j)
    {a₁₂ ij : ℕ} (h₁ : e + a' = a₁₂) (g₁ : i + n = ij) (h₂ : a₁₂ + f = A + a') (g₂ : ij + j = T + n) :
    th hC S sl ψ (S.pl₁ a' n x) (cupH S.P.q hp hT (S.pl₁ e i u) (S.pl₂ f j v)) =
      ((-1 : ℤ) ^ (j * n)) • ψ (sl (cupH S.P.q h₂ g₂ (S.pl₁ a₁₂ ij (cupH M.q h₁ g₁ u x)) (S.pl₂ f j v))) := by
  have L := hC K S.P.gen S.P.q
  have LM := hC K M.gen M.q
  simp only [th, LinearMap.comp_apply, LinearMap.flip_apply, cupL_apply]
  rw [L.2.1 hp rfl (rfl : f + a' = f + a') (by omega : e + (f + a') = A + a') hT rfl (rfl : j + n = j + n)
    (by omega : i + (j + n) = T + n)]
  rw [L.2.2.1 (rfl : f + a' = f + a') (add_comm a' f) (rfl : j + n = j + n) (add_comm n j)]
  rw [← cupL_apply hC S.P.q (by omega : e + (f + a') = A + a') (by omega : i + (j + n) = T + n), map_zsmul, cupL_apply]
  rw [← L.2.1 h₁ h₂ (add_comm a' f) (by omega) g₁ g₂ (add_comm n j) (by omega)]
  rw [← LM.2.2.2.2.1 S.P.gen S.P.q (Model.genMap S.p₁ S.h₁) (Model.genMap_q S.p₁ S.h₁) h₁ g₁ u x]
  rw [map_zsmul, map_zsmul]
