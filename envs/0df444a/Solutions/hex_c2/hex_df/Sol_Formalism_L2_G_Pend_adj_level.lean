-- Prove2me | solution 1 for Formalism.L2.G.Pend.adj_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:35:26.934092+00:00
-- url     : https://prove2.me/submissions/3351c73f-a99e-41d6-9d40-64a126f296bf

import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
import Definitions.hex_35.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NatCastInvMemRp
import Definitions.hex_65.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_OrbitSumStabilizer
import Theorems.hex_7a.hex_3a.Thm_Formalism_L2_G_Pend_adj
import Theorems.hex_71.hex_57.Thm_Formalism_L2_G_Pend_upd_inj
import Theorems.hex_0d.hex_7b.Thm_Formalism_L2_G_Pend_Rel_smul
import Theorems.hex_63.hex_47.Thm_Formalism_L2_G_Pend_Rel_lat
import Theorems.hex_c3.hex_93.Thm_Formalism_L2_G_Pend_mem_upS
import Theorems.hex_fb.hex_a6.Thm_Formalism_L2_G_Pend_mem_dnS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Classical
open Formalism.MainNotions.FormalGroupSystem.Pf Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {P : Places p O Kf} (C : Level P) (v : Fin P.nV) (i : ℕ)
namespace Formalism.L2.G.Pend
theorem _root_.solution {K : Type} [Field K] [CharZero K] (Rc : Finset P.Tup) (hlat : ∀ L ∈ Rc, P.IsLatTup L)
    (hex : ∀ L, P.IsLatTup L → ∃! L0, L0 ∈ Rc ∧ ∃ γ : C.Γ, L = C.smul γ L0)
    (hst : ∀ L, P.IsLatTup L → 0 < Nat.card {γ : C.Γ // C.smul γ L = L})
    (φ : P.Tup → P.Tup → K) (hφ : ∀ (γ : C.Γ) L L1, φ (C.smul γ L) (C.smul γ L1) = φ L L1) :
    ∑ L ∈ Rc, (Nat.card {γ : C.Γ // C.smul γ L = L} : K)⁻¹ *
        ∑ᶠ (A : Submodule (P.W v) (Fin (P.m + 1) → P.Qq v)) (_ : IsEdge p (P.n' v) i ⟨L v, A⟩),
          φ L (Function.update L v A) =
      ∑ L1 ∈ Rc, (Nat.card {γ : C.Γ // C.smul γ L1 = L1} : K)⁻¹ *
        ∑ᶠ (A : Submodule (P.W v) (Fin (P.m + 1) → P.Qq v)) (_ : IsEdge p (P.n' v) i ⟨A, L1 v⟩),
          φ (Function.update L1 v A) L1 := by
  have e1 : ∀ L : P.Tup, ∑ᶠ (A : Submodule (P.W v) (Fin (P.m + 1) → P.Qq v)) (_ : IsEdge p (P.n' v) i ⟨L v, A⟩),
      φ L (Function.update L v A) = ∑ L1 ∈ upS v i L, φ L L1 := by
    intro L
    unfold upS
    rw [Finset.sum_image (fun a _ b _ h => upd_inj v L h)]
    exact finsum_mem_eq_finite_toFinset_sum _ (up_fin P v i (L v))
  have e2 : ∀ L1 : P.Tup, ∑ᶠ (A : Submodule (P.W v) (Fin (P.m + 1) → P.Qq v)) (_ : IsEdge p (P.n' v) i ⟨A, L1 v⟩),
      φ (Function.update L1 v A) L1 = ∑ L ∈ dnS v i L1, φ L L1 := by
    intro L1
    unfold dnS
    rw [Finset.sum_image (fun a _ b _ h => upd_inj v L1 h)]
    exact finsum_mem_eq_finite_toFinset_sum _ (edges_fin P v i (L1 v))
  simp_rw [e1, e2]
  exact adj C.smul (lsmul_one C) (lsmul_mul C) P.IsLatTup Rc hlat hex hst (Rel v i) (Rel_smul C v i) (Rel_lat v i)
    (upS v i) (dnS v i) (fun L _ L1 => mem_upS v i L L1) (fun L1 _ L => mem_dnS v i L L1) φ hφ
end Formalism.L2.G.Pend
