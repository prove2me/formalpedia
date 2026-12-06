-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Comb.secs_sys_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:45:42.068486+00:00
-- url     : https://prove2.me/submissions/cdeef486-4176-4cbf-8a95-9a8e5427cde8

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_d7.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectPullbackSections
import Definitions.hex_e0.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecsMapArrow
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_ef.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesSubobjectStatement
import Definitions.hex_27.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperInfIdealSheavesStatement
import Definitions.hex_94.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystem
import Theorems.hex_57.hex_5d.Thm_GlobalTheory_CompanionTheory_GE_Comb_secs_add
import Theorems.hex_fc.hex_9a.Thm_GlobalTheory_CompanionTheory_GE_Comb_secs_smul
import Theorems.hex_34.hex_8f.Thm_GlobalTheory_CompanionTheory_GE_Comb_secs_mono
import Theorems.hex_63.hex_18.Thm_GlobalTheory_CompanionTheory_GE_Comb_eq_top_of_sup_smul
import Theorems.hex_f9.hex_93.Thm_GlobalTheory_CompanionTheory_GE_Comb_qc_pow
import Theorems.hex_0e.hex_c6.Thm_GlobalTheory_CompanionTheory_GE_Comb_sys_iter
import Theorems.hex_eb.hex_0f.Thm_GlobalTheory_CompanionTheory_GE_secs_powSub
import Theorems.hex_df.hex_14.Thm_GlobalTheory_CompanionTheory_GE_supsecs
import Theorems.hex_33.hex_98.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_univ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Comb
noncomputable section
variable {X : Scheme.{0}} {E : X.Modules}
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [X.Over (Spec (.of A))]
variable {I} {S : ℕ → Subobject E}
variable {D : Subobject E}
namespace GlobalTheory.CompanionTheory.GE.Comb
theorem _root_.solution (hS : ClosedSys I E S) (hE : E.IsQuasicoherent) {U : X.Opens} (hU : IsAffineOpen U)
    (h0 : secs (S 0) U = Set.univ) (n : ℕ) : secs (S n) U = Set.univ := by
  let J : Ideal Γ(X, U) := Ideal.map (toFunctions (A := A) U) I
  let N : Submodule Γ(X, U) Γ(E, U) :=
    { carrier := secs (S n) U
      add_mem' := fun hx hy => secs_add hx hy
      zero_mem' := ⟨0, map_zero _⟩
      smul_mem' := fun r _ hx => secs_smul r hx }
  have hp : ∀ m, Ideal.map (toFunctions (A := A) U) (I ^ m) = J ^ m := fun m => Ideal.map_pow _ _ _
  have h1 : N ⊔ J • ⊤ = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x ∈ secs (S 0) U := by rw [h0]; trivial
    have hle := sys_iter hS 0 n
    rw [zero_add, zero_add] at hle
    have h2 := secs_mono hle U hx
    rw [(GlobalTheory.CompanionTheory.GE.supsecs hE _ _ (hS.qcoh _) (qc_pow I hE _)).2 U hU, GlobalTheory.CompanionTheory.GE.secs_powSub I E hE _ U hU, hp,
      pow_one] at h2
    obtain ⟨s, hs, t, ht, rfl⟩ := h2
    exact Submodule.add_mem_sup hs ht
  have h2 : J ^ (n + 1) • (⊤ : Submodule Γ(X, U) Γ(E, U)) ≤ N := by
    intro x hx
    have := secs_mono (hS.pow_le n) U
    rw [GlobalTheory.CompanionTheory.GE.secs_powSub I E hE _ U hU, hp] at this
    exact this hx
  have h3 := eq_top_of_sup_smul J N h1 (n + 1) h2
  refine Set.eq_univ_of_forall fun x => ?_
  change x ∈ N
  rw [h3]
  trivial
end GlobalTheory.CompanionTheory.GE.Comb
