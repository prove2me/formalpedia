-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieVB.co_onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:51:30.983868+00:00
-- url     : https://prove2.me/submissions/c70ddbfa-bf6a-47ae-9db1-d32e307cf064

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_bd.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOnDualAndBidual
import Definitions.hex_dc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmooth
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_mk_rep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieVB
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {T T' : Type} [CommRing T] [CommRing T']
  {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  {J : Spec (CommRingCat.of B) ⟶ G.left} [IsOpenImmersion J]
  {J₀ : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion J₀]
  {x : Spec (CommRingCat.of T) ⟶ X} {ε : B →+* T}
  {M N : Type} [AddCommGroup M] [Module T M] [Module Tᵐᵒᵖ M] [IsCentralScalar T M]
  [AddCommGroup N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
variable {g : ℕ} {d : Fin g → Derivation A B B} {w : Fin g → B →₀ B}
namespace GlobalTheory.CompanionTheory.Ar.LieVB
theorem _root_.solution (hc : IsChart J J₀) (hε : IsUnitIn J x ε) (hd : IsCoord d w) (y : Fin g → M) :
    ∃ v : LieEx.ob x M ⟶ G, LieEx.zsec x ≫ v = 1 ∧ Co A J ε w v y := by
  have hl : Lifts A ε (defo d ε y) := ⟨fun b => by simp [defo], fun a => by simp [defo]⟩
  obtain ⟨u, hu, hz⟩ := mk_rep hc hε _ hl
  refine ⟨u, hz, _, hu, hl, fun i => ?_⟩
  have key : ∀ k, ε ((w i).sum fun b a => a * d k b) = if k = i then 1 else 0 := fun k => by
    rw [hd.1 i k]; split_ifs <;> simp
  have e : yco ε w (fun b => (defo d ε y b).snd) i =
      ∑ k, ε ((w i).sum fun b a => a * d k b) • y k := by
    simp only [yco, defo, Finsupp.sum, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, Finset.smul_sum, map_sum,
      Finset.sum_smul, map_mul, mul_smul]
    exact Finset.sum_comm
  rw [e]
  simp [key]
end GlobalTheory.CompanionTheory.Ar.LieVB
