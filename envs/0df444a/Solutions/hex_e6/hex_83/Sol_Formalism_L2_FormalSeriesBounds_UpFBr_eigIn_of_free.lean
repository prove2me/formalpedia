-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.UpFBr.eigIn_of_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:54:15.6058+00:00
-- url     : https://prove2.me/submissions/1bcfd641-53cc-4702-acaa-a1669e272062

import Definitions.hex_ef.hex_c2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrR
import Definitions.hex_3d.hex_c8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrS
import Theorems.hex_cf.hex_09.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_eig_at
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.UpFBr
open Formalism.IncomingBounds ValuationFitting
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF IsLocalRing
variable {C : Type} [Field C] [CharZero C] {V : VF C} {OE : Type} [CommRing OE] [StarRing OE] {dd : ℕ} {d : ℕ} [NeZero d]
  {I : Fin 2 → Type} [∀ g, Fintype (I g)]
variable {R : Type} [CommRing R] [Algebra R C]
namespace Formalism.L2.FormalSeriesBounds.UpFBr
theorem _root_.solution (hFree : EigFreeSt) {Y : FBChart C V OE dd} (p : PairData Y d I) (vm : Valuation C NNReal)
    (hv : vm.Integers R) (hsurj : ∀ x : C, V.Ge 0 x → ∃ r : R, algebraMap R C r = x)
    (hR : ∀ x : R, V.Ge 0 (algebraMap R C x))
    (actR : OE → Fin dd → PS R 1 dd) (hact : ∀ a i, Y.B.A.act a i = toC (actR a i))
    (emR : Fin 2 → ZMod d → OE →+* R) (hem : ∀ g a x, algebraMap R C (emR g a x) = p.em g a x) :
    EigIn p R actR emR := by
  have hsep : ∀ g a g' a', emR g a = emR g' a' → g = g' ∧ a = a' := by
    intro g a g' a' h
    by_contra hne
    have hne' : (g, a) ≠ (g', a') := fun h' => hne (by simpa using h')
    obtain ⟨x, hx⟩ := p.em_sep (g, a) (g', a') hne'
    have h1 : p.em g a x = p.em g' a' x := by rw [← hem, ← hem, h]
    dsimp only at hx
    rw [h1, sub_self, AddValuation.map_zero] at hx
    simp at hx
  have key : ∀ τ : OE →+* R, ∃ (s : ℕ) (W : Fin s → Fin dd → R), IsEigBasis actR τ W ∧
      ∀ g a, emR g a = τ → ∃ e : Fin s ≃ {x : I g // p.ty g x = a},
        ∀ c i, algebraMap R C (W c i) = p.u g (e c) i := by
    intro τ
    by_cases h : ∃ g a, emR g a = τ
    · obtain ⟨g, a, rfl⟩ := h
      obtain ⟨s, W, e, hb, hu⟩ := eig_at p hv.hom_inj hsurj hR actR hact (emR g a) g a (hem g a)
      refine ⟨s, W, hb, fun g' a' h' => ?_⟩
      obtain ⟨rfl, rfl⟩ := hsep g' a' g a h'
      exact ⟨e, hu⟩
    · push_neg at h
      obtain ⟨s, W, h1, h2⟩ := hFree C vm R hv dd OE (fun x => linPart (actR x)) τ
      refine ⟨s, W, ?_, fun g a h' => absurd h' (h g a)⟩
      unfold IsEigBasis
      exact ⟨h1, h2⟩
  choose r W hW using key
  unfold EigIn
  exact ⟨r, W, fun τ => (hW τ).1, fun g a => (hW (emR g a)).2 g a rfl⟩
end Formalism.L2.FormalSeriesBounds.UpFBr
