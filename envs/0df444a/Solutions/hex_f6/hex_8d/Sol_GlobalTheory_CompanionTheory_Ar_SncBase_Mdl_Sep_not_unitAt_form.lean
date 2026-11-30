-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.Sep.not_unitAt_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:08:48.876119+00:00
-- url     : https://prove2.me/submissions/e38bb747-d43a-4c38-bcde-8ba7dec4f954

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtOfMulRight
import Definitions.hex_a0.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryGeneratorUnit
import Theorems.hex_22.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_Sep_ratEval_eq_pow_mul
import Theorems.hex_c8.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_Sep_ratEval_X_mul
import Theorems.hex_69.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_Sep_isHomogeneous_X_mul
import Theorems.hex_24.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_Sep_ratEval_regular
import Theorems.hex_97.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_Sep_inChart_of_unitAt
import Theorems.hex_73.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_Char0_unitAt_natCast
import Theorems.hex_af.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_unitAt_of_mul_left
import Theorems.hex_60.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_unitAt_of_mul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Mdl GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.Sep
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.Sep
theorem _root_.solution [CharZero Ω] {x : Fin (N + 1) → Ω} {c c' : Fin (N + 1)} {q : Cpt ξ} {a : Ω}
    (hc : x c ≠ 0) (hq0 : Char0 ξ q) (hc' : InChart ξ x c' q) (har : InChart ξ x c q → a ∈ regAt ξ q)
    (hnon : InChart ξ x c q → ¬ unitAt ξ q a) {m d : ℕ} {H : MRing (fun _ : Unit => Fin (N + 1))} (hm : m ≠ 0)
    (hH : H.IsHomogeneous d) (hv : ratEval x c H = m * a) :
    ¬ unitAt ξ q (ratEval x c' (MvPolynomial.X ⟨(), c⟩ * H)) := by
  intro hunit
  have ht : x c / x c' ∈ regAt ξ q := hc'.2 c
  have h₁ := hunit
  rw [ratEval_X_mul] at h₁
  have htu : unitAt ξ q (x c / x c') := unitAt_of_mul_left h₁ ht (ratEval_regular hc' H)
  have hcq : InChart ξ x c q := inChart_of_unitAt hc hc' htu
  have hr : a ∈ regAt ξ q := har hcq
  have hmu := Char0.unitAt_natCast hq0 hm
  have h₂ := hunit
  rw [ratEval_eq_pow_mul x hc (isHomogeneous_X_mul c hH), ratEval_X_mul, div_self hc, _root_.one_mul, hv] at h₂
  have hma : unitAt ξ q ((m : Ω) * a) :=
    unitAt_of_mul_right h₂ ((regAt ξ q).pow_mem ht _) ((regAt ξ q).mul_mem hmu.2.1 hr)
  exact hnon hcq (unitAt_of_mul_right hma hmu.2.1 hr)
end GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.Sep
