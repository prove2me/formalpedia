-- Prove2me | solution 1 for ProperEqExtensive.AppA.nearQPE_reduces_nearPE
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:22:25.977162+00:00
-- url     : https://prove2.me/submissions/5f34d64a-0a02-4458-a744-9661fe307503

import Mathlib
import Definitions.hex_df.hex_11.Def_ProperEqExtensive_QPE
import Theorems.hex_ef.hex_42.Thm_ProperEqExtensive_Sec2_properEq_isQPE
import Theorems.hex_cf.hex_ae.Thm_CookPvsNP_polyTimeComputable_pairSnd
import Theorems.hex_4d.hex_6c.Thm_CookPvsNP_drop_polyTime

namespace ProperEqExtensive.AppA

open ProperEqExtensive

theorem nearQPE_reduces_nearPE' (C : EFG → Prop) :
    SearchReduces
      (fun c => {y | (¬ ∃ (Γ : EFG) (δ : ℚ), C Γ ∧ 0 < δ ∧ c = Γ.enc ++ encRat δ) ∨
        ∃ (Γ : EFG) (δ : ℚ), C Γ ∧ 0 < δ ∧ c = Γ.enc ++ encRat δ ∧
          ∃ x : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℚ, y = Γ.encProfile x ∧
            ∃ xs : Γ.Profile, Γ.IsQuasiPerfectEq xs ∧ Γ.profDist (Γ.ofRat x) xs ≤ δ})
      (nearPEProblem C) := by
  obtain ⟨g, hg, hgspec⟩ := CookPvsNP.polyTimeComputable_pairSnd Bool Bool
  have hid : CookPvsNP.PolyTimeComputable (fun w : List Bool => w) := by
    simpa using CookPvsNP.drop_polyTime (A := Bool) 0
  refine ⟨fun w => w, g, hid, hg, fun c y hy => ?_⟩
  have hgy : g (pairCode c y) = y := hgspec c y
  rw [hgy]
  rcases hy with h | ⟨Γ, δ, hC, hδ, hc, x, hyx, xs, hPE, hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨Γ, δ, hC, hδ, hc, x, hyx, xs, Sec2.properEq_isQPE Γ xs hPE, hd⟩

end ProperEqExtensive.AppA

open ProperEqExtensive in
theorem solution (C : EFG → Prop) :
    SearchReduces
      (fun c => {y | (¬ ∃ (Γ : EFG) (δ : ℚ), C Γ ∧ 0 < δ ∧ c = Γ.enc ++ encRat δ) ∨
        ∃ (Γ : EFG) (δ : ℚ), C Γ ∧ 0 < δ ∧ c = Γ.enc ++ encRat δ ∧
          ∃ x : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℚ, y = Γ.encProfile x ∧
            ∃ xs : Γ.Profile, Γ.IsQuasiPerfectEq xs ∧ Γ.profDist (Γ.ofRat x) xs ≤ δ})
      (nearPEProblem C) :=
  ProperEqExtensive.AppA.nearQPE_reduces_nearPE' C
