-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.Reside.ker_of_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T11:18:17.844861+00:00
-- url     : https://prove2.me/submissions/697f8773-1909-4323-bccc-aea9992024e4

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_77.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FunKilled
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_95.hex_93.Def_Formalism_LocalToGlobal_Columns_LevPackFrLat
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c0.hex_f8.Thm_GlobalTheory_Glob_ExtraTie_ne_zero
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.Reside
namespace GlobalTheory.Mem.Col2.Reside
theorem _root_.solution {A M N : Type} [AddCommGroup A] [AddCommGroup M] [AddCommGroup N] (f : A →+ M) (ψ : A →+ N)
    (hN : (Nat.card N).Prime) (hf : ∃ a, f a ≠ 0) (hle : ∀ x, ψ x = 0 → f x = 0) (x : A) (hx : f x = 0) : ψ x = 0 := by
  by_contra h0
  haveI : Fact (Nat.card N).Prime := ⟨hN⟩
  haveI : Finite N := Nat.finite_of_card_ne_zero hN.ne_zero
  obtain ⟨a, ha⟩ := hf
  have h1 : AddSubgroup.zmultiples (ψ x) = ⊤ := by
    rcases AddSubgroup.eq_bot_or_eq_top_of_prime_card (AddSubgroup.zmultiples (ψ x)) with h | h
    · exact absurd (AddSubgroup.zmultiples_eq_bot.1 h) h0
    · exact h
  have h2 : ψ a ∈ AddSubgroup.zmultiples (ψ x) := by rw [h1]; trivial
  obtain ⟨k, hk⟩ := h2
  have hk' : k • ψ x = ψ a := hk
  have h3 : ψ (a - k • x) = 0 := by rw [map_sub, map_zsmul, hk', sub_self]
  have h4 := hle _ h3
  rw [map_sub, map_zsmul, hx, smul_zero, sub_zero] at h4
  exact ha h4
end GlobalTheory.Mem.Col2.Reside
