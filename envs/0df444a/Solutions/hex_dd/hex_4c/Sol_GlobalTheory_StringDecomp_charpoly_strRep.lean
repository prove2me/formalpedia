-- Prove2me | solution 1 for GlobalTheory.StringDecomp.charpoly_strRep
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:09:27.725181+00:00
-- url     : https://prove2.me/submissions/11750cfa-6e0b-49ff-a0e4-daf9a1859262

import Mathlib
import Definitions.hex_48.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthDecomposition
import Theorems.hex_01.hex_88.Thm_P2M_GlobalTheory_StringDecomp_twGL_val__ae98591641f9
import Theorems.hex_91.hex_02.Thm_P2M_GlobalTheory_StringDecomp_charpoly_sumRep__dbfe09cf1374
import Theorems.hex_78.hex_92.Thm_P2M_GlobalTheory_StringDecomp_charpoly_zero__e799215b9cf6
import Theorems.hex_23.hex_54.Thm_GlobalTheory_EigenPoint_charpoly_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open GlobalTheory GlobalTheory.StringDecomp
open Formalism.MainNotions.SumRepresentations.At Topology
variable {Γ : Type} [Group Γ] {K : Type} [Field K]

theorem solution [CharZero K] {a : ℕ} (ρ : Γ →* GL (Fin a) K) (e : Γ →* Kˣ) (g : Γ) : ∀ d : ℕ,
    ((strRep ρ e d g : GL _ K) : Matrix (Fin (a * d)) (Fin (a * d)) K).charpoly =
      ∏ j ∈ Finset.range d, ((ρ g : GL _ K) : Matrix (Fin a) (Fin a) K).charpoly.scaleRoots ((e g : K) ^ j) := by
  intro d
  induction d with
  | zero =>
    rw [Finset.prod_range_zero]
    exact GlobalTheory.StringDecomp.charpoly_zero' (Nat.mul_zero a) _
  | succ d ih =>
    show ((sumRep (strRep ρ e d) (twGL ρ (e ^ d)) g : GL _ K) :
      Matrix (Fin (a * d + a)) (Fin (a * d + a)) K).charpoly = _
    rw [GlobalTheory.StringDecomp.charpoly_sumRep', ih, Finset.prod_range_succ,
      GlobalTheory.StringDecomp.twGL_val', GlobalTheory.EigenPoint.charpoly_smul _ (Units.ne_zero _),
      MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
