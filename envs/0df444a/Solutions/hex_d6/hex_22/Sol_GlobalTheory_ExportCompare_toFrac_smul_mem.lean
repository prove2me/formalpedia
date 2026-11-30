-- Prove2me | solution 1 for GlobalTheory.ExportCompare.toFrac_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:46:24.95415+00:00
-- url     : https://prove2.me/submissions/b57096b7-d8c7-4dec-a328-7fcfa2db4f81

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_c9.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ToricLatticeDenominators
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_0d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodPartMemBasisSeries
import Theorems.hex_04.hex_ff.Thm_GlobalTheory_ExportCompare_toFrac_tmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable (O : Type) [CommRing O] [IsDomain O] (F : Type) [AddCommGroup F]
  [Module (FractionRing O) F] [Module O F] [IsScalarTower O (FractionRing O) F]
  (O' : Type) [CommRing O'] [IsDomain O'] [Algebra O O']
namespace GlobalTheory.ExportCompare
theorem _root_.solution (hi : Function.Injective (algebraMap O O')) [Module.Finite O O']
    (V : Submodule (FractionRing O) F) (k : FractionRing O') (x : F) (hx : x ∈ V) :
    k ⊗ₜ[O] x ∈ ((V.restrictScalars O).baseChange O').map (toFrac O F O') := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := O') k
  obtain ⟨a, ha, q', hq'⟩ := (Algebra.IsIntegral.isIntegral (R := O) q).isAlgebraic.exists_nonzero_dvd hq
  have ha' : algebraMap O (FractionRing O) a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O _)).2 ha
  have hq0 : algebraMap O' (FractionRing O') q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O' _)).2 (nonZeroDivisors.ne_zero hq)
  refine ⟨(p * q') ⊗ₜ ((algebraMap O (FractionRing O) a)⁻¹ • x),
    Submodule.tmul_mem_baseChange_of_mem _ (V.smul_mem _ hx), ?_⟩
  have hx' : x = a • ((algebraMap O (FractionRing O) a)⁻¹ • x) := by
    rw [← algebraMap_smul (FractionRing O) a, smul_inv_smul₀ ha']
  conv_rhs => rw [hx', ← TensorProduct.smul_tmul]
  rw [toFrac_tmul]
  congr 1
  rw [← algebraMap_smul O' a, Algebra.smul_def, hq', map_mul, map_mul]
  field_simp
end GlobalTheory.ExportCompare
