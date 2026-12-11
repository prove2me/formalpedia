-- Prove2me | Theorems.hex_20.hex_51.Thm_GlobalTheory_PtExt_Descent_exists_isCob
-- name    : GlobalTheory.PtExt.Descent.exists_isCob
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T12:54:41.563198+00:00
-- url     : https://prove2.me/theorems/20519227-4db2-5521-8d42-a45d343d4dbd
-- title:
--   Descent: exists is Cob
-- statement:
--   The Descent construction uses the exists is Cob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSquare.lean#L91-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSquare.lean#L91-L125

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_c5.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricTwoCocycleSumPowMulStatement
import Definitions.hex_4b.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumTwoPointFunctionMultiplesNaturalCharPStatement
import Definitions.hex_40.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquare
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PtExt GlobalTheory.PtExt.Descent
variable {R : Type} [CommRing R]
variable {A : Over (Sp R)} [GrpObj A]

theorem GlobalTheory.PtExt.Descent.exists_isCob (p : ℕ) (R : Type) [CommRing R] (hp : (p : R) = 0) (A : Over (Sp R)) [GrpObj A]
    [IsCommMonObj A] (f : Fn1 A) (g : Fn2 A) (hf : IsCoc (whole A) f) (hfg : IsAdd f g) (hg : IsSymCoc g)
    (h0 : ∀ (D : Type) [CommRing D] [Algebra R D] (x : Pt A D), x ^ p = 1 → chi p g D x = 0)
    (hr : ∀ (D : Type) [CommRing D] [Algebra R D] (x : Pt A D), ∃ (D' : Type) (_ : CommRing D') (_ : Algebra R D')
      (ψ : D →ₐ[R] D') (z : Pt A D'), (ψ : D →+* D').FaithfullyFlat ∧ z ^ p = spOver ψ ≫ x) :
    ∃ k : Fn0 A, IsCob (whole A) f k := by sorry
