-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.btOrder_restriction
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:58:33.14148+00:00
-- url     : https://prove2.me/submissions/6432fb5c-5bb5-44a2-9862-43ccdb11af81

import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_b8.hex_a4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsIncl
import Definitions.hex_20.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianAdicTorsionTwo
import Theorems.hex_a7.hex_d3.Thm_PositivityTheory_HtPt_Gi_exists_incl
import Theorems.hex_52.hex_db.Thm_PositivityTheory_HtPt_Gi_fin_compare
import Theorems.hex_ce.hex_c2.Thm_PositivityTheory_HtPt_Gi_isLoc_of_ind
import Theorems.hex_0c.hex_b4.Thm_PositivityTheory_HtPt_Gi_ker_abs
import Theorems.hex_37.hex_b7.Thm_PositivityTheory_HtPt_Gi_res_iff_abs
import Theorems.hex_8a.hex_9d.Thm_PositivityTheory_HtPt_Twhopf_lev_nsmul
import Theorems.hex_fd.hex_2e.Thm_PositivityTheory_HtPt_Twhopf_lev_surj
import Theorems.hex_24.hex_a5.Thm_PositivityTheory_HtPt_Twhopf_padic_alg
import Theorems.hex_5b.hex_a1.Thm_PositivityTheory_HtPt_Twhopf_prime_eq_bot_or_max
import Theorems.hex_83.hex_7d.Thm_PositivityTheory_HtPt_Twhopf_tw_hopf
import Theorems.hex_3d.hex_28.Thm_PositivityTheory_HtPt_Twpdiv_incl_lev
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace PositivityTheory.HtPt.Twpdiv
open TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup WithConv GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT Coalgebra Bialgebra
section Lev
variable {La : Type} [AddCommGroup La] (p : ℕ)
end Lev
end PositivityTheory.HtPt.Twpdiv
end
end
section
noncomputable section
namespace PositivityTheory.HtPt.Twpdiv
open TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup WithConv GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT Coalgebra Bialgebra
section Lev
variable {La : Type} [AddCommGroup La] (p : ℕ)
end Lev
end PositivityTheory.HtPt.Twpdiv
end
end
section
noncomputable section
namespace PositivityTheory.HtPt.Twpdiv
open TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup WithConv GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT Coalgebra Bialgebra
section Lev
variable {La : Type} [AddCommGroup La] (p : ℕ)
end Lev
end PositivityTheory.HtPt.Twpdiv
end
end
section
noncomputable section
namespace PositivityTheory.HtPt.Twpdiv
open TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup WithConv GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT Coalgebra Bialgebra
section Lev
variable {La : Type} [AddCommGroup La] (p : ℕ)
end Lev
end PositivityTheory.HtPt.Twpdiv
end
end
section
noncomputable section
namespace PositivityTheory.HtPt.Twpdiv
open TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup WithConv GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT Coalgebra Bialgebra
section Lev
variable {La : Type} [AddCommGroup La] (p : ℕ)
end Lev
end PositivityTheory.HtPt.Twpdiv
end
end
section
noncomputable section
namespace PositivityTheory.HtPt.Twpdiv
open TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup WithConv GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT Coalgebra Bialgebra
section Lev
variable {La : Type} [AddCommGroup La] (p : ℕ)
end Lev
end PositivityTheory.HtPt.Twpdiv
end
end
section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar.BT.SubOrder PositivityTheory.HtPt.Twhopf
namespace PositivityTheory.HtPt.Gi
theorem tw_res : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [IsDomain O] [Algebra O C] (hv : v.Integers O) (hp : v (p : C) < 1) (hO : IsAdicComplete (Ideal.span {(p : O)}) O) (S : Scheme.{0}) [IsLocallyNoetherian S] (G : Over S) [GrpObj G] [IsCommMonObj G] (hG : IsSemiAbelian G) (y : Spec (CommRingCat.of O) ⟶ S) (La : Type) [AddCommGroup La] [Module.Free ℤ La] [Module.Finite ℤ La] (X : TorsTower p G y La) (n : ℕ), (∀ g : LevGrp La p n → O, g ∈ (X.Γ n).btOrder ⊤ ↔ ∃ f ∈ (X.Γ (n + 1)).btOrder ⊤, ∀ a : La, g (lev p n a) = f (lev p (n + 1) (p • a))) ∧ ∀ f : (X.Γ (n + 1)).btOrder ⊤, (∀ a : La, f.1 (lev p (n + 1) (p • a)) = 0) → f ∈ Ideal.span {g : (X.Γ (n + 1)).btOrder ⊤ | ∃ h ∈ (X.Γ (n + 1)).btOrder ⊤, ∀ t, g.1 t = h (t ^ p ^ n) - h 1} := by
  intro p hpp C _ _ _ v O _ _ _ hv hp hO S _ G _ _ hG y La _ _ _ X n
  obtain ⟨-, hH, hN, -, -, -⟩ := padic_alg p C v O hv hp hO
  have hR := prime_eq_bot_or_max C v O hv
  obtain ⟨U, H, h1, h2, h3, h4, -, h6, h7, h8⟩ := tw_hopf p C v O hv hp hO S G hG y La X
  obtain ⟨j, hj, hinj, hker⟩ := exists_incl (m := p) (X.tors n) (X.tors (n + 1))
  have hk : ∀ t, (X.Γ n).pt t ≫ j = (X.Γ (n + 1)).pt (Twpdiv.incl p n t) := fun t => by
    obtain ⟨a, rfl⟩ := lev_surj p n t
    refine (X.tors (n + 1)).inj _ _ _ ?_
    rw [Over.comp_left, Category.assoc, hj, X.compat, Twpdiv.incl_lev]
  obtain ⟨ha, hb, hc⟩ := fin_compare hR j hinj hker _ hk (h1 n) (h1 (n + 1)) (h2 n) (h2 (n + 1)) (h3 n) (h3 (n + 1))
    (h4 (n + 1))
  have down : ∀ k (a : La), lev p (k + 1) (p ^ k • a) ∈ H (k + 1) → lev p 1 a ∈ H 1 := by
    intro k a
    induction k with
    | zero => simp
    | succ k ih => exact fun h => ih ((h7 _ _).2 (by rwa [← mul_smul, ← pow_succ']))
  have up : ∀ k (a : La), lev p 1 a ∈ H 1 → ∃ b c : La, lev p (k + 1) b ∈ H (k + 1) ∧ a = b + p • c := by
    intro k a h
    induction k with
    | zero => exact ⟨a, 0, h, by simp⟩
    | succ k ih =>
      obtain ⟨b, c, hb, rfl⟩ := ih
      obtain ⟨b', hb', e⟩ := h8 _ b hb
      obtain ⟨d, hd⟩ := (Twpdiv.lev_eq_iff p _ _ _).1 e.symm
      exact ⟨b', c + p ^ k • d, hb', by
        rw [smul_add, ← mul_smul, ← pow_succ', ← hd]; abel⟩
  refine ⟨fun g => ?_, fun f hf => ?_⟩
  · rw [res_iff_abs (Twpdiv.incl p n) (h4 n) (h4 (n + 1)) (isLoc_of_ind (h6 n)) (isLoc_of_ind (h6 (n + 1)))
      (fun t ht => by
        obtain ⟨a, rfl⟩ := lev_surj p n t
        exact (h7 n a).2 ht) ha hb g]
    refine exists_congr fun f => and_congr_right fun _ => ⟨fun h a => h _, fun h t => ?_⟩
    obtain ⟨a, rfl⟩ := lev_surj p n t
    exact h a
  · refine ker_abs (Twpdiv.incl p n) (h4 (n + 1)) (isLoc_of_ind (h6 (n + 1)))
      (fun t => by rw [← map_pow, Twpdiv.lev_pow, map_one]) (fun s hs => ?_) hc f fun t => ?_
    · obtain ⟨a, rfl⟩ := lev_surj p (n + 1) s
      rw [← lev_nsmul] at hs
      obtain ⟨b, c, hb, rfl⟩ := up n a (down n a hs)
      refine ⟨lev p n c, ?_⟩
      rw [Twpdiv.incl_lev, add_comm b, Twpdiv.lev_add, QuotientGroup.mk_mul_of_mem _ hb]
    · obtain ⟨a, rfl⟩ := lev_surj p n t
      exact hf a
end PositivityTheory.HtPt.Gi
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
theorem solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [IsDomain O] [Algebra O C] (hv : v.Integers O) (hp : v (p : C) < 1) (hO : IsAdicComplete (Ideal.span {(p : O)}) O) (S : Scheme.{0}) [IsLocallyNoetherian S] (G : Over S) [GrpObj G] [IsCommMonObj G] (hG : IsSemiAbelian G) (y : Spec (CommRingCat.of O) ⟶ S) (La : Type) [AddCommGroup La] [Module.Free ℤ La] [Module.Finite ℤ La] (X : TorsTower p G y La) (n : ℕ), (∀ g : LevGrp La p n → O, g ∈ (X.Γ n).btOrder ⊤ ↔ ∃ f ∈ (X.Γ (n + 1)).btOrder ⊤, ∀ a : La, g (lev p n a) = f (lev p (n + 1) (p • a))) ∧ ∀ f : (X.Γ (n + 1)).btOrder ⊤, (∀ a : La, f.1 (lev p (n + 1) (p • a)) = 0) → f ∈ Ideal.span {g : (X.Γ (n + 1)).btOrder ⊤ | ∃ h ∈ (X.Γ (n + 1)).btOrder ⊤, ∀ t, g.1 t = h (t ^ p ^ n) - h 1} := by
  exact @PositivityTheory.HtPt.Gi.tw_res
