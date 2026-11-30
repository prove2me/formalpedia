-- Prove2me | solution 1 for LateralTheory.E.longPf.four_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:32:09.824134+00:00
-- url     : https://prove2.me/submissions/c5ecdda6-4a1f-48dc-86bf-ffe1f7574281

import Definitions.hex_87.hex_f7.Def_Development_EtaleCohomology_EtaleSheaves_CxDescPf
import Definitions.hex_f3.hex_30.Def_Development_EtaleCohomology_EtaleSheaves_longPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.longPf
open LateralTheory.E.CxDescPf
namespace LateralTheory.E.longPf
theorem _root_.solution {A B C D A' B' C' D' : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C'] [AddCommGroup D']
    (α : A →+ B) (β : B →+ C) (γ : C →+ D) (α' : A' →+ B') (β' : B' →+ C') (γ' : C' →+ D')
    (a : A →+ A') (b : B →+ B') (c : C →+ C') (d : D →+ D')
    (h2 : Function.Exact α β) (h2' : Function.Exact α' β') (h3 : Function.Exact β γ)
    (s1 : ∀ x, b (α x) = α' (a x)) (s2 : ∀ x, c (β x) = β' (b x)) (s3 : ∀ x, d (γ x) = γ' (c x))
    (ha : Function.Surjective a) (hb : Function.Injective b) (hd : Function.Injective d) : Function.Injective c := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have : γ x = 0 := hd (by rw [s3, hx, map_zero, map_zero])
  obtain ⟨y, rfl⟩ := (h3 x).1 this
  have : β' (b y) = 0 := by rw [← s2]; exact hx
  obtain ⟨z', hz'⟩ := (h2' (b y)).1 this
  obtain ⟨z, rfl⟩ := ha z'
  have : α z = y := hb (by rw [s1, hz'])
  rw [← this]; exact h2.apply_apply_eq_zero z
end LateralTheory.E.longPf
