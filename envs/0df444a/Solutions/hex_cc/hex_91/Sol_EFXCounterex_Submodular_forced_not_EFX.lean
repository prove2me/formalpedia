-- Prove2me | solution 1 for EFXCounterex.Submodular.forced_not_EFX
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:46:42.061213+00:00
-- url     : https://prove2.me/submissions/8c3f143d-489d-4af5-9f56-bc79cb109067

import Definitions.hex_19.hex_29.Def_LittleCharity_EFX_Setting
import Definitions.hex_ca.hex_32.Def_EFXCounterex_Submodular_Setting
import Definitions.hex_4e.hex_a2.Def_EFXCounterex_Submodular_Instance

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

open EFXCounterex.Submodular

private theorem pairVal_le_six (i : Fin 3) (a b : GoodKind) :
    pairVal i a b ≤ 6 := by
  cases a <;> cases b <;> simp only [pairVal]
  all_goals try split_ifs
  all_goals omega

private theorem u_le_six (i : Fin 3) (S : Finset (Fin 8)) : u i S ≤ 6 := by
  unfold u
  split_ifs
  · norm_num
  · norm_num
  · have hsup : (S.offDiag.sup (fun p => pairVal i (kind p.1) (kind p.2)) : ℕ) ≤ 6 :=
      Finset.sup_le (fun p _ => pairVal_le_six i (kind p.1) (kind p.2))
    exact_mod_cast hsup

private theorem pair_bundle_value_le_six (i : Fin 3) (a : Fin 8) :
    v i {a, gy} ≤ 6 := by
  have hcard : ({a, gy} : Finset (Fin 8)).card ≤ 2 := by
    simpa using Finset.card_insert_le a ({gy} : Finset (Fin 8))
  have hnot : ¬ ∃ T ∈ ({a, gy} : Finset (Fin 8)).powerset, IsExceptionalTriple i T := by
    rintro ⟨T, hT, he⟩
    have hle := Finset.card_le_card (Finset.mem_powerset.mp hT)
    have hthree := he.1
    omega
  simpa only [v, if_neg hnot] using u_le_six i ({a, gy} : Finset (Fin 8))

private theorem erased_exceptional_certificate :
    ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      ∀ b : Fin 8, kind b = .typ j →
        ∃ g ∈ insert b (insert gx (typeGoods k)),
          IsExceptionalTriple i ((insert b (insert gx (typeGoods k))).erase g) := by
  decide

theorem solution :
    ∀ X : Fin 3 → Finset (Fin 8), IsForcedAllocation X → ¬ LittleCharity.EFX.IsEFX v X := by
  intro X hX hEFX
  rcases hX with ⟨σ, a₁, a₂, b₁, b₂, ha₁, ha₂, haa, hb₁, hb₂, hbb, hX₀, hX₁, hX₂⟩
  have h01 : σ (0 : Fin 3) ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ (0 : Fin 3) ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ (1 : Fin 3) ≠ σ 2 := σ.injective.ne (by decide)
  obtain ⟨g, hg, he⟩ := erased_exceptional_certificate (σ 0) (σ 1) (σ 2)
    h01 h02 h12 b₁ hb₁
  have hex : ∃ T ∈ ((insert b₁ (insert gx (typeGoods (σ 2)))).erase g).powerset,
      IsExceptionalTriple (σ 0) T :=
    ⟨_, Finset.mem_powerset.mpr (Finset.Subset.refl _), he⟩
  have hseven : v (σ 0) ((insert b₁ (insert gx (typeGoods (σ 2)))).erase g) = 7 := by
    simp only [v, if_pos hex]
  have hbad := hEFX (σ 0) (σ 1) g (by rw [hX₁]; exact hg)
  rw [hX₁, hX₀, hseven] at hbad
  have hsmall := pair_bundle_value_le_six (σ 0) a₁
  linarith
